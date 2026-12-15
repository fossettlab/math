"""Residual verification of the compressed cut. Run with assertions enabled."""

import ctypes as ct
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import sys
import time
import numpy as np

ROOT = Path(__file__).resolve().parent
OLD = ROOT
lib = ct.CDLL(str(ROOT / "product.dylib"))
tapslib = ct.CDLL(str(OLD / "enclosure.dylib"))
ptr = np.ctypeslib.ndpointer(dtype=np.float64, flags="C_CONTIGUOUS")
lib.multiply.argtypes = [ct.c_int] * 3 + [ptr] * 3
tapslib.taps.argtypes = [ptr]
tapslib.taps.restype = None
N, L, Q, M = 320, 256, 258, 40
D = M * L
TILE = 256


def digest(p: Path) -> str:
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def planes(a):
    return np.ascontiguousarray([a.real, a.imag], dtype=np.float64)


def bound(a, x):
    assert np.all(np.abs(a.real) <= x) and np.all(np.abs(a.imag) <= x)


def product(a, b):
    _, m, k = a.shape
    n = b.shape[2]
    assert b.shape == (2, k, n)
    out = np.empty((2, m, n))
    assert lib.multiply(m, k, n, a, b, out) == 1
    return out


def compression(pool):
    v = np.load(ROOT / "projection.npy")
    assert v.shape == (N, M) and v.dtype == np.complex128
    bound(v, 1)
    gram = product(planes(v.conj().T), planes(v))
    bound(gram[0] + 1j * gram[1] - np.eye(M), 1e-11)
    # Sum anti-diagonals of tensor products, stopping after the last supported lag.
    z = np.zeros((N, M, M), complex)
    for i in range(N):
        z[i:] += v[i, None, :, None] * v[: N - i, None, :]
    bound(z, 1.01)
    kernel = np.empty((2, 161, L * Q))
    tapslib.taps(kernel)
    bound(kernel, 0.004)
    a = planes(z.reshape(N, -1).T)
    b = np.empty((M, M, L * Q), complex)
    idx = np.minimum(np.arange(1, N + 1), np.arange(N - 1, -1, -1))

    def piece(j):
        sl = slice(j, j + TILE)
        p = product(a, np.ascontiguousarray(kernel[:, idx, sl]))
        b[:, :, sl] = (p[0] + 1j * p[1]).reshape(M, M, -1)

    list(pool.map(piece, range(0, L * Q, TILE)))
    return b.reshape(M, M, L, Q).transpose(0, 2, 1, 3).reshape(D, M * Q)


def run():
    assert lib.ready() == tapslib.environment() == 1
    prior = json.loads((OLD / "inputs.json").read_text())
    for name, h in prior["files"].items():
        assert digest(OLD / name) == h
    start = time.monotonic()
    f = np.load(ROOT / "factor.npy", mmap_mode="r")
    s = np.load(ROOT / "sign.npy")
    assert f.shape == (D, D) and f.dtype == np.complex128
    assert s.shape == (D,) and s.dtype == np.float64 and np.all(abs(s) == 1)
    with ThreadPoolExecutor(8) as pool:
        b = compression(pool)
        print("projection", time.monotonic() - start, flush=True)
        blocks = range(0, D, TILE)
        for mat in (f, b):
            square = 0
            for i in blocks:
                part = planes(mat[i : i + TILE])
                bound(part, 128)
                # Directed magnitude ceilings at scale 256.
                upper = np.ceil(np.abs(part) * 256).astype(np.int64)
                square += int((upper * upper).sum())
            assert square < (1000 * 256) ** 2
        for i in blocks:
            assert np.all(f[i : i + TILE, i + TILE :] == 0)
        worst = 0.0
        for j in blocks:
            rhs = [
                planes(b[j : j + TILE, k : k + TILE].conj().T)
                for k in range(0, M * Q, TILE)
            ]
            signed = f[j : j + TILE, : j + TILE] * s[: j + TILE]
            rhs.extend(
                planes(-signed[:, k : k + TILE].conj().T)
                for k in range(0, j + TILE, TILE)
            )

            def test(i):
                total = np.zeros((2, TILE, TILE))
                for k, right in enumerate(rhs):
                    if k * TILE < M * Q:
                        offset = k * TILE
                        a = b[i : i + TILE, offset : offset + TILE]
                    else:
                        offset = (k - (M * Q + TILE - 1) // TILE) * TILE
                        a = f[i : i + TILE, offset : offset + TILE]
                    total += product(planes(a), right)
                if i == j:
                    total[0].flat[:: TILE + 1] -= 0.085
                peak = float(np.max(abs(total)))
                assert peak < 1e-9, (i, j, peak)
                return peak

            worst = max(worst, *pool.map(test, range(j, D, TILE)))
            print(j, worst, time.monotonic() - start, flush=True)
    result = dict(
        shift="0.085",
        positive=int(sum(s > 0)),
        negative=int(sum(s < 0)),
        max_component=worst,
        dimension=D,
        files={
            n: digest(ROOT / n)
            for n in [
                "projection.npy",
                "sign.npy",
                "factor.npy",
                "certify.py",
                "product.c",
                "build.sh",
                "search.py",
            ]
        },
    )
    (ROOT / "receipt.json").write_text(json.dumps(result, indent=2) + "\n")
    print(result)


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Assertions required")
    run()
