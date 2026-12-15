"""Limit the number of above-threshold singular values of a single cut."""

import json
import sys
from fractions import Fraction as F
import numpy as np
from gain import planes, product, lib, tapslib, bound, ROOT, GRID


def dot(a, b):
    g = product(planes(a), planes(b))
    return g[0] + 1j * g[1]


def reference_lower(k):
    nodes = np.empty((161, 2))
    for i in range(161):
        tapslib.node((77 * (160 - i) % GRID) / GRID, np.zeros(160), nodes[i])
    weights = 2 * nodes[:, 0]
    weights[-1] = 1
    h = dot(np.tile(weights, (4, 1)), k)[0].reshape(256, 258)
    bound(h, 1)
    v = np.linalg.svd(h, full_matrices=False)[2][0].conj()[:, None]
    bound(v, 1)
    assert dot(np.tile(v.conj().T, (4, 1)), np.tile(v, (1, 4)))[0, 0].real < 1.00001
    y = dot(h, np.tile(v, (1, 4)))
    bound(y, 7)
    assert dot(y.conj().T, y)[0, 0].real > 5.725**2
    assert F("5.724") ** 2 > F("5.72") ** 2 * F("1.00002")


def run():
    assert lib.ready() and tapslib.environment()
    taps = np.empty((2, 161, 256 * 258))
    tapslib.taps(taps)
    bound(taps, 0.004)
    k = taps[0] + 1j * taps[1]
    reference_lower(k)
    # Compute the Gram of the flattened kernels. Zero-pad the output dimension.
    g = dot(np.pad(k, ((0, 3), (0, 0))), np.pad(k.conj().T, ((0, 0), (0, 3))))
    idx = np.minimum(np.arange(1, 321), np.arange(319, -1, -1))
    a = g[np.ix_(idx, idx)]
    for i in range(318, -1, -1):
        a[i, i:319] += a[i + 1, i + 1 :]
        a[i + 1 :, i] = a[i, i + 1 :].conj()
    bound(a, 300)
    v = np.load(ROOT / "projection.npy")[:, :28]
    bound(dot(v.conj().T, v) - np.eye(28), 1e-11)
    z = dot(v.T, a)
    bound(z, 100000)
    captured = dot(z, v.conj())
    values = captured.diagonal().real
    assert (values > 0).all() and values.sum() > 40620.5
    assert F("40620.5") - F("0.4") > 40620 * F("1.000001")
    tail = F(340) / F("0.286") ** 2
    result = dict(
        captured=float(values.sum()),
        cut_ceiling=28 * 256 + int(tail),
        gain_lower="5.72",
    )
    print(result)
    (ROOT / "ceiling.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Assertions required")
    run()
