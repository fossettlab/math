"""Ball checks of the sampled reduction. See METHODS.md.

Use unscaled taps P, the original finite contour and two different
inertia tests. A third, separate calculation counts the idealized model.
No fit to that model, asymptotic rate or use of experimental data.
"""

from math import prod

import numpy as np
from check_sparse_balls import Polynomial, positive_inertia, require, square, winding
from flint import acb, acb_mat, arb, ctx

I = acb(0, 1)
SHIFTS = (-2, -1, 0, 1, 2)  # twice the log multiplier
CASES = ((1, 3, 28, 1), (1, 2, 31, 1), (4, 5, 24, 1), (1, 3, 32, 2))


def poles(coeff, radius, count, alpha):
    """Propose from the leading asymptotics. Prove with the actual taps."""
    H = len(coeff)
    p = Polynomial(coeff)
    eps = arb(2) ** -128
    pi = arb.pi()
    roots, derivatives = [], []
    for k in range(1, count + 1):
        X = ((2 * k - arb(1) / 4) / alpha).sqrt()
        d = (2 * pi * alpha.sqrt() * X).log()
        z = ((-I * 2 * pi * alpha * X - d / X) / arb(H).sqrt()).exp().mid()
        for _ in range(12):
            y, yp = p.at(z)
            if y.abs_upper() + H**3 * eps**2 < yp.abs_lower() * eps:
                break
            z = (z - y / yp).mid()
        else:
            raise ArithmeticError(f"unresolved Newton disk {k}")
        require(eps < z.abs_lower() and z.abs_upper() + eps < radius, "annulus")
        if roots:
            require(roots[-1].abs_upper() < z.abs_lower() - 2 * eps, "radial order")
        roots.append(z + square(eps))
        derivatives.append(yp + square(H**3 * eps))
    return roots, derivatives


def above(B, threshold):
    """Count singular values above threshold by direct Hermitian dilation."""
    n = B.nrows()
    require(threshold > 0 and n == B.ncols(), "bad dilation")
    h = acb_mat(2 * n, 2 * n)
    for i in range(n):
        for k in range(n):
            h[i, n + k] = B[i, k]
            h[n + k, i] = B[i, k].conjugate()
    for k in range(2 * n):
        h[k, k] = -threshold
    # Numerical eigenvectors only propose a change of coordinates.
    mat = np.array([[complex(x) for x in row] for row in h.tolist()])
    q = acb_mat(np.linalg.eigh(mat)[1].tolist())
    t = q.conjugate().transpose() * h * q
    count = 0
    for i in range(2 * n):
        off = sum(t[i, k].abs_upper() for k in range(2 * n) if k != i)
        require(abs(t[i, i].real) > off, "dilation inertia not separated")
        count += int(t[i, i].real > 0)
    require(count <= n, "dilation count")
    return count


def factor(z, w):
    return (z - w) / (1 - w.conjugate() * z)


def projected(nodes, a, first, last, project=True):
    """R_JJ diag(a_J) R_JJ^t via ordered disk products, ordinary transpose."""
    start = 0 if project else first
    r = acb_mat(last - first, last - first)
    for i in range(first, last):
        z = nodes[i]
        prefix = nodes[start:i]
        diag = prod((abs(factor(z, w)) for w in prefix), start=arb(1))
        r[i - first, i - first] = diag
        for k in range(i + 1, last):
            v = nodes[k]
            g = ((1 - abs(z) ** 2) * (1 - abs(v) ** 2)).sqrt()
            change = prod(factor(v, w) / factor(z, w) for w in prefix)
            r[i - first, k - first] = diag * change * g / (1 - z.conjugate() * v)
    return sandwich(r, a[first:last])


def sandwich(r, diagonal):
    m = acb_mat(len(diagonal), len(diagonal))
    for k, value in enumerate(diagonal):
        m[k, k] = value
    return r * m * r.transpose()


def model(d, D, p):
    u = acb_mat(len(p), len(p))
    c = acb(1)
    for k in range(len(p)):
        for h in range(len(p) - k):
            u[h, h + k] = c
        c *= (k - I * d / arb.pi()) / (k + 1)
    return sandwich(u, [((-(d - 1) * t - I * arb.pi() * t**2) / D).exp() for t in p])


def run(num, den, j, divisor):
    pi = arb.pi()
    alpha = arb(num) / den
    H = int((j**3 * arb(j).log() / divisor).ceil().unique_fmpz())
    D = alpha * H / j**3
    nu = alpha * H / (2 * j**2) + arb(1) / 8
    d = (2 * pi * (alpha * H).sqrt() / j).log()
    N = int((8 * D * j / 9).floor().unique_fmpz())
    U = ((2 * N + arb(3) / 4) / alpha).sqrt()
    radius = (-(2 * pi * alpha.sqrt() * U).log() / (arb(H).sqrt() * U)).exp()
    tau = (arb(H) / alpha).sqrt() * (
        (alpha / H).sqrt() / (2 * (alpha / j).sin_pi())
    ) ** j
    coeff = [
        acb(arb(num * n**2 % (2 * den * H)) / (den * H)).exp_pi_i() for n in range(H)
    ]
    m, lower = winding(coeff, radius)
    require(m == N, "unexpected number of poles")
    delta = (tau * radius ** (1 - H) / lower).upper()
    nodes, deriv = poles(coeff, radius, m, alpha)
    inv = [p * z**H / tau for z, p in zip(nodes, deriv, strict=True)]
    a = [1 / (v * (1 - abs(z) ** 2)) for v, z in zip(inv, nodes, strict=True)]
    gram = [
        [(1 - (z.conjugate() * w) ** H) / (1 - z.conjugate() * w) for w in nodes]
        for z in nodes
    ]

    # Diagnostics use a smaller finite window than the asymptotic proof.
    p = [k + 1 - nu for k in range(m)]
    first = sum(t < -3 * D for t in p)
    last = m - sum(t > 3 * D for t in p)
    require(0 < first < last < m, "empty block")
    require(all(abs(t) < 3 * D for t in p[first:last]), "ambiguous window")
    late = sum(x.abs_upper() for x in a[last:])
    cofactors = [
        prod(1 / abs(factor(z, w)) ** 2 for k, w in enumerate(nodes[:last]) if i != k)
        for i, z in enumerate(nodes[:last])
    ]
    eta2 = (sum(cofactors) * sum(abs(z) ** (2 * H) for z in nodes[:last])).upper()
    inverse = sum((cofactors[i] / abs(a[i])).upper() for i in range(first))
    projected_b = projected(nodes, a, first, last)
    unprojected_b = projected(nodes, a, first, last, False)
    ideal = model(d, D, p[first:last])
    finite, bracket, predicted, missing = [], [], [], []

    def original(b):
        ref = [positive_inertia(gram, inv, b + t) - m for t in (delta, -delta)]
        require(0 <= ref[0] == ref[1] <= m, "full finite inertia")
        return ref[0]

    def bounds(b):
        loss = delta + late
        require(b > loss and (1 - eta2) / (b + loss) > inverse, "vacuous bound")
        hi = 1 / ((1 - eta2) / (b + loss) - inverse)
        lo = 1 / (1 / (b - loss) + inverse)
        return tuple(first + above(projected_b, t) for t in (hi, lo))

    for twice in SHIFTS:
        b = (-arb(twice) / 2).exp()
        finite.append(original(b))
        lower_count, upper_count = bounds(b)
        require(lower_count <= finite[-1] <= upper_count, "projected bracket missed")
        bracket.append((lower_count, upper_count))
        predicted.append(first + above(ideal, b))
        missing.append(first + above(unprojected_b, b))
    print(f"alpha={num}/{den} j={j} H={H} m={m} E={first} J={last - first}")
    print("D g_finite", D.str(7), (d / D).str(7))
    print(
        "contour late eta2 inverse", *(x.str(5) for x in (delta, late, eta2, inverse))
    )
    print("full", finite, "projected bounds", bracket)
    print("ideal", predicted, "unprojected", missing, flush=True)
    # Stress the asymptotic replacement at a finer resolution. Select only
    # the first certified mismatch per case. This is a search, not a rate.
    discrepancy = 0
    for n in range(-63, 64):
        if n % 32 == 0:
            continue
        b = (-arb(n) / 64).exp()
        target = first + above(ideal, b)
        low, high = bounds(b)
        if low == high and low != target:
            actual = original(b)
            require(actual == low, "stress bracket missed")
            print(
                f"finite discrepancy s={n}/64 full={actual} ideal={target}", flush=True
            )
            discrepancy = 1
            break
    control = sum(x != y for x, y in zip(finite, missing, strict=True))
    return sum(x == y for x, y in bracket), control, discrepancy


if __name__ == "__main__":
    ctx.prec = 192
    results = [run(*case) for case in CASES]
    resolved, negative, differences = map(sum, zip(*results, strict=True))
    require(negative > 0, "control did not distinguish the projection")
    require(resolved == len(CASES) * len(SHIFTS), "unresolved coarse grid")
    print(f"PASS {resolved} singleton bounds, {negative} control mismatches.")
    print(f"Extra grid distinguished the ideal model in {differences} cases.")
