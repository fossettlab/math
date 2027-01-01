"""Ball check for the inverse pole method in Appendix Q (half sweep).

Reference environment: python-flint 0.9.0 / NumPy 2.3.5. Approximate
eigenvectors are only proposals. Every count requires strict ball tests.
See METHODS.md for the finite argument and limits of this test.
"""

import argparse
import itertools
import math

import numpy as np
from flint import acb, acb_mat, arb, ctx


def require(condition, msg):
    if not condition:
        raise ArithmeticError(msg)


def square(radius):
    side = arb(0, radius.upper())
    return acb(side, side)


def taps(H):
    # P(z) = sqrt(H) a(z), phase period 4H in the numerator.
    return [acb(arb(n * n % (4 * H)) / (2 * H)).exp_pi_i() for n in range(H)]


def winding(a, r):
    """Certify a lower bound and the integer winding number at radius r."""
    require(0 < r < 1, "invalid contour radius")
    inv = 1 / (1 - r)
    size = 1 << math.ceil(math.log2(80 * float(inv)))
    h = 2 * arb.pi() / size
    order = 9
    rem = ((h * inv) ** order + r**size) * inv
    err = square(rem)
    # Real t in [0,1] on a clockwise arc. DFT of the Taylor coefficients.
    coeff = [v * r**n for n, v in enumerate(a[:size])]
    table = []
    for k in range(order):
        table.append(acb.dft(coeff + [0] * (size - len(coeff))))
        if k + 1 < order:
            scale = acb(0, -h / (k + 1))
            coeff = [v * n * scale for n, v in enumerate(coeff)]
    angle = arb(0)
    lower = arb(1)

    def accumulate(row):
        speed = sum(k * v.abs_upper() for k, v in enumerate(row[1:], 1))

        def val(t):
            value = row[-1]
            for c in reversed(row[:-1]):
                value = value * t + c
            return value

        def arc(t, step, left, right, depth):
            nonlocal angle, lower
            margin = (left.abs_lower() - step * speed - rem).lower()
            if margin > left.abs_lower() / 4:
                lower = min(lower, margin)
                angle += ((right + err) / (left + err)).arg()
                return
            require(depth < 18, "arc does not separate from zero")
            mid = val(t + step / 2)
            arc(t, step / 2, left, mid, depth + 1)
            arc(t + step / 2, step / 2, mid, right, depth + 1)

        arc(arb(0), arb(1), row[0], sum(row), 0)

    for row in zip(*table, strict=True):
        accumulate(row)
    count = (-angle / (2 * arb.pi())).unique_fmpz()
    require(count is not None and 0 < count < len(a), "winding not isolated")
    return int(count), lower


class Polynomial:
    """Evaluate P and P' by rectangular splitting, avoiding long ball recurrences."""

    def __init__(self, a):
        self.s = math.isqrt(len(a)) + 1
        self.mat = acb_mat(self.s, self.s, a + [0] * (self.s**2 - len(a)))

    def at(self, z):
        s = self.s
        u = [z**i for i in range(s)]
        block = z**s
        v = [block**i for i in range(s)]
        col = acb_mat(s, 2, [x for i, val in enumerate(u) for x in (val, i * val)])
        row = acb_mat(2, s, v + [s * i * val for i, val in enumerate(v)])
        m = row * (self.mat * col)
        return m[0, 0], (m[1, 0] + m[0, 1]) / z


def isolate(a, r, count):
    H = len(a)
    poly = Polynomial(a)
    roots = []
    deriv = []
    eps = arb(2) ** -85
    for i in range(1, count + 1):
        q = ((4 * i - arb(1) / 2) / H).sqrt()
        d = (arb.pi() * (2 * arb(H)).sqrt() * q).log()
        z = (-acb(0, arb.pi()) * q - d / (H * q)).exp().mid()
        for _ in range(10):
            y, yp = poly.at(z)
            if y.abs_upper() + H**3 * eps**2 < yp.abs_lower() * eps:
                break
            z = (z - y / yp).mid()
        else:
            raise ArithmeticError(f"Newton disk failed at {i}")
        require(z.abs_upper() + eps < r and z.abs_lower() > eps, "disk outside annulus")
        require(all((z - t).abs_lower() > eps for t in roots), "overlapping disks")
        roots.append(z + square(eps))
        deriv.append(yp + square(H**3 * eps))
    return roots, deriv


def positive_inertia(gram, inv, t):
    """Count positives of [[G,t/D*],[t/D,conj(G)]] by verified congruence."""
    m = len(inv)
    # Positive dyadic congruence keeps the proposed eigenbasis well scaled.
    scales = [
        arb(2) ** (-max(0, int(float((1 + abs(v) * t).log()) / math.log(2))) // 2)
        for v in inv
    ]
    B = acb_mat(2 * m, 2 * m)
    for i in range(m):
        for k in range(m):
            x = gram[i][k] * scales[i] * scales[k]
            B[i, k] = x
            B[m + i, m + k] = x.conjugate()
        x = inv[i] * t * scales[i] ** 2
        B[m + i, i] = x
        B[i, m + i] = x.conjugate()
    approx = np.array([[complex(x) for x in row] for row in B.tolist()])
    _, vectors = np.linalg.eigh(approx)
    Q = acb_mat(vectors.tolist())
    T = Q.conjugate().transpose() * (B * Q)
    positives = 0
    for i in range(2 * m):
        off = sum(T[i, k].abs_upper() for k in range(2 * m) if k != i)
        require(abs(T[i, i].real) > off, "inertia not separated")
        positives += int(T[i, i].real > 0)
    return positives


def certify(H, j, frac, shifts):
    a = taps(H)
    root2H = (2 * arb(H)).sqrt()
    d = (arb.pi() * root2H / j).log()
    r = (-arb(frac) * j * d / H).exp()
    # sqrt(H) v_j
    tau = root2H / (2 * root2H * (arb(1) / (2 * j)).sin_pi()) ** j
    m, lower = winding(a, r)
    error = (tau * r ** (1 - H) / lower).upper()
    nodes, deriv = isolate(a, r, m)
    # Optional ordering test for the analytic pole labels.
    for u, w in itertools.pairwise(nodes):
        require(u.abs_upper() < w.abs_lower(), "pole order not certified")
    # Orthogonal projections onto H samples of unnormalized geometric columns.
    gram = [
        [(1 - (z.conjugate() * w) ** H) / (1 - z.conjugate() * w) for w in nodes]
        for z in nodes
    ]
    inv = [p * z**H / tau for z, p in zip(nodes, deriv, strict=True)]
    counts = []
    for twice in shifts:
        t = (-arb(twice) / 2).exp()
        require(error < t, "contour term too large")
        bounds = [positive_inertia(gram, inv, t + x) - m for x in (error, -error)]
        require(
            0 <= bounds[0] == bounds[1] <= m, f"unresolved count {bounds} at {twice=}"
        )
        counts.append(bounds[0])
    print(
        f"{H=} {j=} {m=} minP>={lower.str(5)} error<={error.str(5)} {counts=}",
        flush=True,
    )
    return counts


def horizon(j):
    value = (j**3 * arb(j).log().sqrt()).ceil().unique_fmpz()
    require(value is not None, "horizon rounding failed")
    return int(value)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("j", type=int)
    parser.add_argument("--horizon", type=int)
    parser.add_argument("--fraction", default="0.72")
    parser.add_argument(
        "--shifts",
        type=int,
        nargs="+",
        default=[-2, -1, 0, 1, 2],
        help="twice the log shift",
    )
    args = parser.parse_args()
    ctx.prec = 128
    require(args.j >= 2 and 0 < arb(args.fraction) < 1, "invalid parameters")
    if args.horizon is None:
        H = horizon(args.j)
    else:
        H = args.horizon
    require(H > 0, "invalid horizon")
    certify(H, args.j, args.fraction, args.shifts)
