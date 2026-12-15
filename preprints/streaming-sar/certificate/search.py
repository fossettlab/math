"""Find a signed square factor for a temporal compression of the wide cut."""

import time
from pathlib import Path
import numpy as np
from concurrent.futures import ThreadPoolExecutor
from certify import ROOT, compression, lib, tapslib

SHIFT = 0.085
BLOCK = 256

def signed_factor(g):
    # Store a block lower triangular factor. Use only the lower triangle of g.
    n = len(g)
    s = np.zeros(n)
    for i in range(0, n, BLOCK):
        sl = slice(i, i + BLOCK)
        vals, u = np.linalg.eigh(g[sl, sl])
        s[sl] = np.sign(vals)
        root = np.sqrt(abs(vals))
        g[sl, sl] = u * root
        j = i + BLOCK
        if j < n:
            g[j:, sl] = g[j:, sl] @ (u * (s[sl] / root))
            h = g[j:, sl] * s[sl]
            for b in range(j, n, BLOCK * 4):
                end = min(n, b + BLOCK * 4)
                g[b:end, j:end] -= h[b - j : end - j] @ g[j:end, sl].conj().T
        if i % (BLOCK * 4) == 0:
            print(
                i,
                sum(s > 0),
                float(abs(g[:, sl]).max()),
                time.monotonic() - start,
                flush=True,
            )
    return s


if __name__ == "__main__":
    start = time.monotonic()
    assert lib.ready() == tapslib.environment() == 1
    with ThreadPoolExecutor(8) as pool:
        b = compression(pool)
    print("built", b.shape, time.monotonic() - start, flush=True)
    g = b @ b.conj().T
    del b
    g.flat[:: len(g) + 1] -= SHIFT
    print("Gram", time.monotonic() - start, flush=True)
    s = signed_factor(g)
    for i in range(0, len(g), BLOCK):
        g[i : i + BLOCK, i + BLOCK :] = 0
    print(
        "positive",
        sum(s > 0),
        "max",
        abs(g).max(),
        "norm",
        np.linalg.norm(g),
        flush=True,
    )
    np.save(ROOT / "sign.npy", s)
    np.save(ROOT / "factor.npy", g)
