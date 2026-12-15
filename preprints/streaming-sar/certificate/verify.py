"""Verify the stored realization, independent of the design procedure."""

import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from fractions import Fraction as F
import json
import numpy as np

ROOT = Path(__file__).resolve().parent
WIDE = ROOT
sys.path.insert(0, str(WIDE))
from gain import lib, tapslib, product, planes, bound, digest  # noqa: E402

GRID = 2048
CAP = 0.269


def grid(p: np.ndarray) -> np.ndarray:
    """Propose a phase grid, then check it using the inherited MPFR routine."""

    def phase(x):
        return 400 * x - 2 * np.angle(1 - np.exp(1j * x[:, None]) * p).sum(axis=1)

    goal = phase(np.zeros(1))[0] + 2 * np.pi * 400 * np.arange(GRID) / GRID
    lo = np.zeros(GRID)
    hi = np.full(GRID, 2 * np.pi)
    for _ in range(53):
        mid = (lo + hi) / 2
        mask = phase(mid) < goal
        lo = np.where(mask, mid, lo)
        hi = np.where(mask, hi, mid)
    turns = np.r_[mid / (2 * np.pi), 1.0]
    turns[0] = 0
    assert np.all(np.diff(turns) > 0)
    zeros = planes(np.pad(p, (0, 80 - len(p))))
    roots = np.empty((GRID + 1, 2))
    angles = np.array([tapslib.node(t, zeros, roots[i]) for i, t in enumerate(turns)])
    assert np.all(np.diff(angles) < 1.228)
    return roots[:-1, 0] + 1j * roots[:-1, 1]


def maps(weights, inputs):
    """Recover all stored input maps for this test, including feedthrough."""
    roots = np.empty((257, 2))
    for j in range(257):
        tapslib.node(j / 257, np.zeros(160), roots[j])
    phase = (roots[:, 0] + 1j * roots[:, 1])[
        np.arange(256)[:, None] * np.arange(258) % 257
    ]
    left = planes(weights.reshape(-1, 16))
    v = product(left, planes(np.pad(inputs, ((0, 0), (0, 2)))))
    a = (v[0] + 1j * v[1])[:, :258].reshape(256, -1, 258) * phase[:, None, :]
    a = a.transpose(1, 0, 2).reshape(a.shape[1], -1)
    bound(a, 1)
    upper = np.ceil(abs(planes(a)) * 256).astype(np.int64)
    assert int((upper * upper).sum()) < (256 * 256) ** 2
    return a


def rows(z, p):
    """Reference cosine coefficients with delay and the negative model weights."""
    powers = np.ones((len(z), 321), complex)
    for i in range(320):
        powers[:, i + 1] = powers[:, i] * z
    powers[:, :160] += powers[:, 320:160:-1]
    den = 1 - z[:, None] * p
    y = z[:, None] / den
    bound(y, 500)
    bound(y * den - z[:, None], 1e-11)
    return planes(np.column_stack((powers[:, :161], -np.ones(len(z)), -y)))


def test(h):
    assert lib.ready()
    bound(h, 1)
    g = product(planes(h), planes(h.conj().T))
    a = CAP**2 * np.eye(256) - (g[0] + 1j * g[1])
    b = np.linalg.cholesky(a)
    bound(b, 1)
    gram = product(planes(b), planes(b.conj().T))
    bound(a - (gram[0] + 1j * gram[1]), 1e-9)


