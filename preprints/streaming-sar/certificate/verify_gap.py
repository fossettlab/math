"""Verify all row groups jointly on a common phase grid."""

from pathlib import Path
import json
import sys
from concurrent.futures import ThreadPoolExecutor
import numpy as np

ROOT = Path(__file__).resolve().parent

import verify as v
from verify import planes, product, bound, tapslib, digest

GRID = 4096
ORDERS = (38, 36, 34, 33)
v.CAP = 0.280


def grid(p):
    def phase(x):
        return 462 * x - 2 * np.angle(1 - np.exp(1j * x[:, None]) * p).sum(axis=1)

    target = phase(np.zeros(1))[0] + 2 * np.pi * 462 * np.arange(GRID) / GRID
    lo = np.zeros(GRID)
    hi = np.full(GRID, 2 * np.pi)
    for _ in range(53):
        mid = (lo + hi) / 2
        ok = phase(mid) < target
        lo = np.where(ok, mid, lo)
        hi = np.where(ok, hi, mid)
    t = np.r_[mid / (2 * np.pi), 1.0]
    t[0] = 0
    assert np.all(np.diff(t) > 0)
    roots = np.empty((GRID + 1, 2))
    args = -338 * 2 * np.pi * t
    for group in np.pad(p, (0, 160 - len(p))).reshape(2, 80):
        buf = planes(group)
        args += np.array([tapslib.node(x, buf, roots[i]) for i, x in enumerate(t)])
    assert np.max(np.diff(args)) < 0.710
    return roots[:-1, 0] + 1j * roots[:-1, 1]


def run():
    assert v.lib.ready() and tapslib.environment()
    data = np.load(ROOT / "model.npz")
    ps = []
    tables = []
    kernel = np.empty((2, 161, 256 * 258))
    tapslib.taps(kernel)
    bound(kernel, 0.004)
    for j, m in enumerate(ORDERS):
        p, a = data[f"p{j}"], data[f"a{j}"]
        assert p.shape == (m,) and a.shape == (m + 1, 64 * 258)
        assert p.dtype == a.dtype == np.complex128
        assert np.max(p.real**2 + p.imag**2) < 0.996
        bound(a, 1)
        assert (np.ceil(abs(planes(a)) * 256).astype(np.int64) ** 2).sum() < (
            256 * 256
        ) ** 2
        ps.append(p)
        tables.append(
            np.concatenate(
                (kernel[:, :, j * 64 * 258 : (j + 1) * 64 * 258], planes(a)), axis=1
            )
        )
    z = grid(np.concatenate(ps))
    with ThreadPoolExecutor(8) as pool:
        for i in range(0, GRID, 128):
            left = [v.rows(z[i : i + 128], p) for p in ps]

            def piece(k):
                j, b = divmod(k, 43)
                return product(
                    left[j],
                    np.ascontiguousarray(tables[j][:, :, b * 384 : (b + 1) * 384]),
                )

            a = np.concatenate(list(pool.map(piece, range(4 * 43))), axis=2)
            list(pool.map(v.test, (a[0] + 1j * a[1]).reshape(-1, 256, 258)))
            print(i + 128, flush=True)
    files = [
        ROOT / "model.npz",
        Path(__file__),
        Path(v.__file__),
        v.WIDE / "gain.py",
        v.WIDE / "certify.py",
        v.WIDE / "product.c",
        ROOT / "enclosure.c",
    ]
    result = dict(
        grid=GRID,
        states=sum(ORDERS) * 64,
        cap=v.CAP,
        hashes={str(f.relative_to(ROOT)): digest(f) for f in files},
    )
    (ROOT / "certificate.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Assertions required")
    run()
