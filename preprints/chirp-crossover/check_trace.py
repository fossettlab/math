"""Independent finite checks of (K), (S), and the shift direction.

The projection is computed from the exact Gram integrals on the half-line,
independently from the sequence of two by two analytic factors. A finite
node list has one unmatched node for the shift. It does not have a periodic
determinant. Double precision, synthetic matrices only.
"""

import numpy as np


def trial(D, g, m):
    h = 1 / D
    d = D * g
    n = np.arange(-m, m + 1)
    nodes = n * h + 1j * g / (2 * np.pi)
    A = np.exp(-(d - 1) * n * h - 1j * np.pi * n**2 * h)
    c = np.array([np.ones(len(A)), A]).T.copy()
    c /= np.linalg.norm(c, axis=1)[:, None]
    unit = np.eye(2, dtype=complex)

    def kernel(z, w):
        return -1 / (2j * np.pi * D * (z - np.conj(w)))

    gram = kernel(nodes[:, None], nodes) * (c.conj() @ c.T)

    def gram_projection(z, w):
        rhs = c.conj() * kernel(nodes[:, None], w)
        return (c.T * kernel(z, nodes)) @ np.linalg.solve(gram, rhs)

    def M(z):
        return np.diag([1, np.exp(2j * np.pi * z + 1j * np.pi * h + h)])

    def assemble(order):
        factors = []

        def theta(z):
            value = unit
            for node, Q in factors:
                b = (node.conjugate() / node) * (z - node) / (z - node.conjugate())
                value = value @ (unit + (b - 1) * Q)
            return value

        for j in order:
            col = theta(nodes[j]).conj().T @ c[j]
            factors.append((nodes[j], np.outer(col, col.conj()) / np.vdot(col, col)))
        return theta

    direct = assemble(range(len(n)))
    alternate = assemble(np.argsort(abs(n)))
    points = (-1.73, -0.25, 0, 0.67, 2.3)
    errors = []
    for x in points:
        errors.append(np.linalg.norm(direct(x).conj().T @ direct(x) - unit))
        errors.append(np.linalg.norm(direct(x) - alternate(x)))
        Q = gram_projection(x + h, x)
        R = np.linalg.solve(direct(x), M(x) @ direct(x + h))
        errors.append(abs(np.trace(R) - np.trace(M(x) @ (unit + 2j * np.pi * Q))))
        for z, w in ((x + h, x), (x + 0.073j, x - 0.43 + 0.147j)):
            independent = gram_projection(z, w)
            product = kernel(z, w) * (unit - direct(z) @ direct(w).conj().T)
            errors.append(np.linalg.norm(independent - product))
    for z, col in zip(nodes, c):
        errors.append(np.linalg.norm(col.conj() @ direct(z)))
    for z, col in zip(nodes[:-1], c[:-1]):
        errors.append(np.linalg.norm(col.conj() @ M(z) @ direct(z + h)))
    # The last index has no next node. A large residual is expected.
    missing = np.linalg.norm(c[-1].conj() @ M(nodes[-1]) @ direct(nodes[-1] + h))
    assert max(errors) < 1e-9 and missing > 1e-4
    print(D, g, m, max(errors), "unmatched", missing)


if __name__ == "__main__":
    for case in [(4.3, 0.7, 10), (2.25, 1.8, 14), (1.25, 3.4, 16), (0.8, 5.0, 16)]:
        trial(*case)
