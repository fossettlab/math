"""Graph projection diagnostic for the reduced matrix. Eigenvalues are floating point."""

import numpy as np
from flint import acb, acb_mat, arb, ctx


def graph_corner(D, g, C=2, center="0.5", extra=0, tilt=1, residual=False):
    """Top left corner of the orthogonal complement of the graph."""
    m = int(C * D)
    n = 2 * m
    ctx.prec = 128 + int(9 * D * float(g)) + extra
    d = arb(str(g)) * D
    u = [acb(1)]
    for k in range(1, n):
        u.append(u[-1] * acb(k - 1, -d / arb.pi()) / k)
    # Rows [A U^t, -U^-1] scaled by max(1,|A|).
    P, Q = acb_mat(n, n), acb_mat(n, n)
    for j in range(n):
        t = arb(j - m + 1) - arb(center)
        h = -(d - tilt) * t / D
        b = max(h, arb(0))
        p = acb(h - b, -arb.pi() * t * t / D).exp()
        q = (-b).exp()
        for k in range(j + 1):
            P[j, k] = p * u[j - k]
        for k in range(j, n):
            Q[j, k] = q * u[k - j].conjugate()

    def star(A):
        return A.conjugate().transpose()

    G = P * star(P) + Q * star(Q)
    error = arb(0)
    if residual:
        # Candidate only. Re-evaluate the full residual using ball arithmetic.
        # G >= exp(-d) I and P* G^-1 P <= I, hence
        # ||P* G^-1 (GY-P)|| <= exp(d/2) ||GY-P||.
        Y = G.solve(P, algorithm="approx").mid()
        defect = G * Y - P
        if not all(z.is_finite() for z in defect.entries()):
            raise ArithmeticError("non-finite residual")
        error = (d / 2).exp() * n * max(z.abs_upper() for z in defect.entries())
        B = star(P) * Y
    else:
        B = star(P) * G.solve(P)
    if not all(z.is_finite() and z.rad() + error < arb("1e-12") for z in B.entries()):
        raise ArithmeticError("increase precision")
    return np.array(B.tolist(), complex)


def spectrum(D, g, C=2, center="0.5", extra=0, tilt=1):
    eigen = np.linalg.eigvalsh(graph_corner(D, g, C, center, extra, tilt))
    y = np.clip(eigen, 1e-14, 1 - 1e-14)
    return 0.5 * np.log(y / (1 - y))


if __name__ == "__main__":
    for g in (0.5, 1, 2, 4):
        for D in (32, 48):
            x = spectrum(D, g)
            print(g, D, np.round(x[(x > 0) & (x < 3)], 4), flush=True)
