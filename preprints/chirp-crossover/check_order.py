"""Finite triangular graph moves, fractional shifts, and residual checks.

First part uses float64 algebra. Large graph entries are avoided by evaluating
the graph norms on an exactly parametrized graph frame in the middle basis.
"""

import numpy as np
from check_crossover import graph_corner


def trial(D, g, nu):
    d = g * D
    C = 6
    m = int(C * D)
    n = np.arange(-m, m + 1)
    size = len(n)
    c = np.ones(size, complex)
    for j in range(1, size):
        c[j] = c[j - 1] * (j - 1 - 1j * d / np.pi) / j
    diff = n[None, :] - n[:, None]
    U = np.triu(c[diff])
    Ui = U.conj()

    def diag(center):
        t = n - center
        return np.exp(-(d - 1) * t / D - 1j * np.pi * t * t / D)

    a = diag(nu)
    K = (U * a) @ U.T
    reflected = (U.T / a.conj()) @ U
    errs = [
        np.linalg.norm(reflected[::-1, ::-1] - (U * diag(-nu)) @ U.T)
        / np.linalg.norm(K)
    ]
    for r in (np.sqrt(2), np.pi / 4, 0.91 * D):
        T = np.exp(-d * r / D) * (U * np.exp(-2j * np.pi * r * n / D)) @ Ui
        assert np.linalg.norm(T, 2) < 1 + 1e-10
        new = (U * diag(nu - r)) @ U.T
        phase = np.exp((r + 1j * np.pi * (2 * nu * r - r**2)) / D)
        errs.append(np.linalg.norm(T @ K - K @ T.T) / np.linalg.norm(K))
        errs.append(np.linalg.norm(phase * T @ K - new) / np.linalg.norm(K))

    # Graph columns (U^-t tau, U A tau) with a bounded joint Gram.
    scale = np.maximum(1, abs(a))
    columns = np.vstack((Ui.T / scale, U * (a / scale)))
    frame, upper = np.linalg.qr(columns)
    tau = np.linalg.inv(upper) / scale[:, None]
    x = frame[:size]
    y = frame[size:]
    assert (
        np.linalg.norm(Ui.T @ tau - x) + np.linalg.norm(U @ (a[:, None] * tau) - y)
        < 1e-8
    )
    changes = []
    for k in (1, int(D / 2), int(np.ceil(D)) - 1):
        W = np.eye(size, k=-k)
        q = np.exp(-2j * np.pi * k / D)
        Q = np.diag(np.exp(-2j * np.pi * k * n / D))
        lam = np.exp((-(d - 1) + 1j * np.pi * (2 * nu - k)) * k / D)
        L = lam * W @ Q @ (U * q**diff) @ Ui
        errs.append(
            np.linalg.norm(a[:, None] * (lam * Q @ W.T) - W.T * a) / np.linalg.norm(a)
        )
        # Formula in section 2. The leading part of the commutator
        # affects the input. Its trailing part affects only the output.
        delta = lam * Q @ ((W.T @ U.T - U.T @ W.T) @ x)
        head = delta.copy()
        head[-k:] = 0
        tail = delta - head
        dx = Ui.T @ head
        dy = -U @ (a[:, None] * tail)
        changes.append(max(np.linalg.norm(dx), np.linalg.norm(dy)))
        new_x = L.T @ x + dx
        new_y = W.T @ y + dy
        candidate = np.vstack((new_x, new_y))
        errs.append(np.linalg.norm(candidate - frame @ (frame.conj().T @ candidate)))
    print(D, g, nu, "identity", max(errs), "graph corrections", max(changes))
    assert max(errs) < 1e-7
    assert max(changes) < 1e-5


if __name__ == "__main__":
    for shape in [(10.25, 0.55, 0.37), (12, 0.5, 0.5), (18.5, 0.36, 0.15)]:
        trial(*shape)
    for D, g, center in [(8, 0.5, "0.37"), (12, 2, "0.5"), (16, 4.9, "0.5")]:
        direct = graph_corner(D, g, center=center, extra=1800)
        residual = graph_corner(D, g, center=center, residual=True)
        err = np.max(abs(direct - residual))
        print(D, g, "corner discrepancy", err)
        assert err < 2.1e-12
