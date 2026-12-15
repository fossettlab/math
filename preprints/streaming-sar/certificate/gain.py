"""Refine the reference gain cap on a uniform grid using exact tap symmetry."""

import ctypes as ct
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
import json
import numpy as np
from certify import ROOT, tapslib, lib, ptr, bound, product, planes, digest

GRID = 4096
CAP = 5.75
tapslib.node.argtypes = [ct.c_double, ptr, ptr]
tapslib.node.restype = ct.c_double


def check(a):
    assert lib.ready()
    bound(a, 1)
    p = planes(a)
    gram = product(p, planes(a.conj().T))
    h = CAP**2 * np.eye(256) - (gram[0] + 1j * gram[1])
    b = np.linalg.cholesky(h)
    bound(b, 6)
    g = product(planes(b), planes(b.conj().T))
    bound(h - (g[0] + 1j * g[1]), 1e-9)


def run():
    assert tapslib.environment()
    roots = np.empty((GRID, 2))
    for j in range(GRID):
        tapslib.node(j / GRID, np.zeros(160), roots[j])
    taps = np.empty((2, 161, 256 * 258))
    tapslib.taps(taps)
    bound(taps, 0.004)
    # Pad to a multiple of four for the last group of frequencies.
    grid = np.arange(GRID // 2 + 4)[:, None]
    weights = 2 * roots[grid * np.arange(160, -1, -1) % GRID, 0]
    weights[:, -1] = 1
    with ThreadPoolExecutor(8) as pool:
        for i in range(0, len(grid), 128):
            left = planes(weights[i : i + 128])

            def piece(j):
                return product(left, np.ascontiguousarray(taps[:, :, j : j + 256]))

            blocks = list(pool.map(piece, range(0, 256 * 258, 256)))
            p = np.concatenate(blocks, axis=2)
            arr = (p[0] + 1j * p[1]).reshape(-1, 256, 258)
            list(pool.map(check, arr))
            print(i, len(arr), flush=True)
    cosine = 1 - (F(22, 7) * 160 / GRID) ** 2 / 2
    assert F("5.751") / cosine < F("5.80")
    (ROOT / "gain.json").write_text(
        json.dumps(
            dict(grid=GRID, cap=CAP, upper="5.80", source=digest(ROOT / "gain.py")),
            indent=2,
        )
        + "\n"
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    run()
