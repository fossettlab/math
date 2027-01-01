"""Finite the reduced matrix diagnostics for the density and the analytic trace.

Use the environment of METHODS.md. Only the graph corner is built
with ball arithmetic. All eigensolves, FFTs and comparisons are float64.
"""

from math import asinh, pi, sqrt

import numpy as np
from check_crossover import graph_corner


def predicted(g, width):
    """Integral of the proposed even density over the centered window."""
    a = sqrt(2 * g) / pi
    s = min(width, sqrt(max(0, 1 - a * a)))
    return 2 * s - s * sqrt(s * s + a * a) - a * a * asinh(s / a)


def moments(B, D, g, P, modes, size, center=0.5):
    """Fourier moments of the right graph projection at plane momentum P."""
    m = len(B) // 2
    u = (np.arange(size) + 0.5) / size
    phase = 2 * pi * (D * P + center) * u - (D * g / pi) * np.log(2 * np.sin(pi * u))
    # All transforms have the same half-grid convention. It cancels
    # on the exterior diagonal. Restore it on the finite interval.
    c = np.fft.fft(np.exp(1j * phase)) / size
    n = np.arange(-m + 1, m + 1)
    corr = np.exp(-1j * pi * n / size)
    finite = (np.eye(len(B)) - B) @ (corr * c[n])
    result = []
    for k in modes:
        # Test against momentum P+k/D. X is zero below, one above J.
        test = np.roll(c, k) * np.exp(1j * pi * k / size)
        value = np.vdot(corr * test[n], finite)
        value += np.vdot(test[m + 1 : size // 2], c[m + 1 : size // 2])
        result.append(value)
    return np.array(result)


def theory(g, P, modes):
    """Predicted moments only in the phase with positive limiting mass."""
    radius = sqrt(P * P + 2 * g / pi**2)
    a = (radius - P) / 2
    # Nonnegative P outside the band has just one jump.
    assert P >= 0
    b = max(a, 1 - (radius + P) / 2)
    q = 1 / (1 + np.exp(2 * P))
    result = []
    for k in modes:
        if k == 0:
            result.append(1 - b + q * (b - a))
        else:
            r = 2j * pi * k
            result.append((q * np.exp(-r * a) + (1 - q) * np.exp(-r * b) - 1) / r)
    return np.array(result)


def compare(D, g):
    try:
        B = graph_corner(D, g, residual=True)
    except ArithmeticError:
        # Keep the same enclosure threshold after a failed ball solve.
        extra = 256 + int(5 * D * g)
        print(f"    D={D} increasing precision by {extra} bits", flush=True)
        B = graph_corner(D, g, extra=extra, residual=True)
    z = np.linalg.eigvalsh(B)
    assert min(z) > -1e-10 and max(z) < 1 + 1e-10
    assert np.max(np.abs(z + z[::-1] - 1)) < 1e-10
    y = np.clip(z, 1e-14, 1 - 1e-14)
    logs = np.abs(0.5 * np.log(y / (1 - y)))
    widths = (0.125, 0.25, 0.5, 1.0)
    counts = [int(sum(logs < s)) for s in widths]
    discrepancy = max(abs(k / D - predicted(g, s)) for k, s in zip(counts, widths))
    print(f"{D:3d} g={g} counts={counts} max_count_err={discrepancy:.7f}", flush=True)
    if g >= pi**2 / 2:
        return
    mode_err, trace_err, mesh_change = [], [], []
    modes = (0, 1, 2)
    for P in (0, 0.1, 0.25, 0.4, 0.6, 0.8, 1.1):
        coarse = moments(B, D, g, P, modes, 2**16)
        fine = moments(B, D, g, P, modes, 2**18)
        mode_err.append(max(abs(fine - theory(g, P, modes))))
        mesh_change.append(max(abs(fine - coarse)))
        trace = np.real(np.exp(-1j * pi * P) * (1 + 2j * pi * fine[1]))
        trace_err.append(abs(trace - np.cos(sqrt(pi**2 * P**2 + 2 * g))))
    print(
        f"    max_moment_err={max(mode_err):.7f} max_trace_err={max(trace_err):.7f}"
        f" max_mesh_change={max(mesh_change):.7f}",
        flush=True,
    )


if __name__ == "__main__":
    import sys

    for g in map(float, sys.argv[1:] or (0.5, 1, 2, 3.36, 4, 4.9, 5, 6)):
        print(
            g, "predicted", [round(predicted(g, s), 7) for s in (0.125, 0.25, 0.5, 1)]
        )
        for D in (24, 48, 72):
            compare(D, g)
