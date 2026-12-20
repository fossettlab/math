"""Sweeps, finite cut spectra and the inverse-lag correction."""

from math import pi, sqrt

import numpy as np

FAMILIES = ((0.5, 0.0, 0.0), (0.8, 0.0, 0.0), (0.7, 0.5, 0.3))
SIZES = (256, 512, 1024, 2048)


def amplitude(q: np.ndarray, slope: float) -> np.ndarray:
    """Use a nonconstant complex amplitude only in the curved case."""
    return (1 + slope * q) * np.exp(1j * slope * q**2)


def taps(h: int, alpha: float, curve: float, slope: float) -> np.ndarray:
    """Physical lags 1,..,H in the demodulated normalization."""
    q = 1 - np.arange(1, h + 1) / h
    phase = alpha * ((1 - curve) * q**2 / 2 + curve * q**3 / 3)
    return amplitude(q, slope) * np.exp(2j * pi * h * phase) / sqrt(h)


def spectrum(coefficients: np.ndarray, rho: float = 1.0) -> np.ndarray:
    """Compute singular values of an optionally weighted strictly causal Hankel cut."""
    m = len(coefficients)
    weights = rho ** (-np.arange(1.0, m + 1))
    h = np.pad(coefficients * weights, (0, m - 1))
    idx = np.arange(m)
    return np.linalg.svd(h[np.add.outer(idx, idx)], compute_uv=False)


def smooth(x: np.ndarray) -> np.ndarray:
    """Smooth increasing transition from zero at 0 to one at 1."""
    x = np.clip(x, 0, 1)
    with np.errstate(divide="ignore"):
        left, right = np.exp(-1 / x), np.exp(-1 / (1 - x))
    return left / (left + right)


def correction(h: int, b: float, grid: int) -> np.ndarray:
    """Half-sweep correction in H-scaled units. Return coefficients for lags H+1,..,2H."""
    v = np.arange(grid) / grid
    q = 2 * v
    active = (q > 1 / 3) & (q < 1)
    x = q[active]
    d = 1 / (1 - np.exp(-2j * pi * v[active]))
    g = sqrt(2) * np.exp(1j * pi / 4)
    target = d**2 / g
    delta = 0.15 * b
    mask = smooth((b - delta - abs(target)) / delta)
    mask *= smooth((x - 1 / 3) * 20) * smooth((1 - x) * 20)
    symbol = np.zeros(grid, dtype=complex)
    # f(q)-qv = -v^2. The conjugate phase sends the auxiliary lag to -Hq.
    symbol[active] = mask * target * np.exp(2j * pi * h * v[active] ** 2)
    return np.fft.ifft(symbol)[-1 : -h - 1 : -1]
