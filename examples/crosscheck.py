"""Floating-point cross-check of Section VII by FFT compression and LAPACK inertia."""

import argparse
import json
from pathlib import Path

import numpy as np
from scipy.linalg import get_blas_funcs, get_lapack_funcs
from scipy.optimize import brentq

CERT = (
    Path(__file__).resolve().parents[1] / "preprints" / "streaming-sar" / "certificate"
)
# Section VII defines the geometry, shift, phase winding and grid size.
C = 299792458
LAG, ROWS, CHANNELS = 320, 256, 258
SHIFT, GRID, WINDING = 0.085, 4096, 462
BLOCK = 32  # Batch size only. It divides the row count and phase grid.


def taps() -> np.ndarray:
    """Evaluate every lag separately, including both ends of the aperture."""
    r = 30 + np.arange(ROWS) * C / 6e9
    x = (np.arange(LAG + 1) - LAG / 2) * 2 / 150
    t = 2 * np.hypot(x[:, None], r) / C
    freq = np.linspace(6e9, 9e9, CHANNELS)
    return np.exp(2j * np.pi * t[:, :, None] * freq) / np.sqrt(CHANNELS * (LAG + 1))


def inertia(a: np.ndarray) -> int:
    """Count positive directions of the lower-triangle Hermitian matrix in place."""
    fact = get_lapack_funcs("hetrf", (a,))
    d, piv, info = fact(a, lower=1, overwrite_a=1)
    if info:
        raise ArithmeticError(f"Hermitian factorization returned {info}")
    i = count = 0
    while i < len(piv):
        step = 1 if piv[i] > 0 else 2
        if step == 2 and (i + 1 == len(piv) or piv[i] != piv[i + 1]):
            raise ArithmeticError("Invalid paired pivot")
        vals = np.linalg.eigvalsh(d[i : i + step, i : i + step], UPLO="L")
        if not np.isfinite(vals).all() or (vals == 0).any():
            raise ArithmeticError("Singular or nonfinite pivot")
        count += int(np.count_nonzero(vals > 0))
        i += step
    return count


def lower(k: np.ndarray) -> dict:
    """Obtain the cut inertia without reading the signed factor or signs."""
    v = np.load(CERT / "projection.npy")
    n = v.shape[1]
    # The two time factors use transpose, without conjugation. Linear convolution
    # gives the coefficient at lag i+j+1. Drop lag zero from the tap array.
    w = np.fft.fft(v, n=2 * LAG, axis=0)
    conv = np.fft.ifft(w[:, :, None] * w[:, None, :], axis=0)[:LAG]
    b = np.empty((n * ROWS, n * CHANNELS), complex, order="F")
    for i in range(n):
        block = conv[:, i, :].T @ k[1:].reshape(LAG, -1)
        b[i * ROWS : (i + 1) * ROWS] = (
            block.reshape(n, ROWS, CHANNELS).transpose(1, 0, 2).reshape(ROWS, -1)
        )
    gram = get_blas_funcs("herk", (b,))(1.0, b, lower=1)
    del b
    gram.flat[:: len(gram) + 1] -= SHIFT
    positive = inertia(gram)
    norm2 = float(np.linalg.norm(v, 2) ** 2)
    if positive != 6039 or not norm2 <= 1.000001:
        raise AssertionError((positive, norm2))
    return {"positive": positive, "projection_norm_squared": norm2}


def upper(k: np.ndarray) -> dict:
    """Rebuild equal phase nodes with scalar Brent solves and evaluate transfer matrices."""
    with np.load(CERT / "model.npz") as f:
        groups = [(f[f"p{i}"], f[f"a{i}"]) for i in range(4)]
    poles = np.concatenate([p for p, _ in groups])
    if not np.max(abs(poles)) < 0.998:
        raise AssertionError("Pole outside stated disk")

    def phase(t: float) -> float:
        return float(
            WINDING * t - 2 * np.imag(np.log(1 - np.exp(1j * t) * poles)).sum()
        )

    start = phase(0)
    theta = [0.0] + [
        brentq(lambda t: phase(t) - target, 0.0, 2 * np.pi)
        for target in start + 2 * np.pi * WINDING * np.arange(1, GRID) / GRID
    ]
    gap = float(np.diff([phase(t) for t in theta + [2 * np.pi]]).max())
    if not gap < 0.711:
        raise AssertionError(gap)
    z = np.exp(1j * np.asarray(theta))
    for begin in range(0, GRID, BLOCK):
        q = z[begin : begin + BLOCK, None]
        full = q ** np.arange(LAG + 1) @ k.reshape(LAG + 1, -1)
        approx = np.hstack([a[0] + (q / (1 - q * p)) @ a[1:] for p, a in groups])
        err = (full - approx).reshape(BLOCK, ROWS, CHANNELS)
        slack = 0.28**2 * np.eye(ROWS) - err @ err.conj().transpose(0, 2, 1)
        if not np.isfinite(np.linalg.cholesky(slack)).all():
            raise ArithmeticError(begin)
    witness = np.exp(2j * np.pi * 77 / GRID) ** np.arange(LAG + 1) @ k.reshape(
        LAG + 1, -1
    )
    gain = float(np.linalg.norm(witness.reshape(ROWS, CHANNELS), 2))
    if not gain > 5.72:
        raise AssertionError(gain)
    return {
        "nodes_checked": GRID,
        "node_cap": 0.28,
        "max_phase_gap": gap,
        "gain_witness": gain,
    }


def gain(k: np.ndarray) -> dict:
    """Test the uniform reference grid directly without folding symmetric taps."""
    for begin in range(0, GRID, BLOCK):
        theta = 2 * np.pi * np.arange(begin, begin + BLOCK) / GRID
        weights = np.exp(1j * np.outer(theta, np.arange(LAG + 1)))
        full = (weights @ k.reshape(LAG + 1, -1)).reshape(BLOCK, ROWS, CHANNELS)
        slack = 5.75**2 * np.eye(ROWS) - full @ full.conj().transpose(0, 2, 1)
        if not np.isfinite(np.linalg.cholesky(slack)).all():
            raise ArithmeticError(begin)
    cap = 5.75 / np.cos(np.pi * (LAG // 2) / GRID)
    if not cap < 5.80:
        raise AssertionError(cap)
    return {
        "nodes_checked": GRID,
        "reference_node_cap": 5.75,
        "interpolated_cap": float(cap),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    tests = {"lower": lower, "upper": upper, "gain": gain}
    parser.add_argument("part", choices=tests)
    part = parser.parse_args().part
    print(json.dumps(tests[part](taps()), indent=2))
