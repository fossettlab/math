"""Test the predicted half-integer transitions with full scalar chirp matrices."""

import csv
import sys
from math import asin, atanh, exp, pi, sin, sqrt

import numpy as np

from kappa_one.check_one import FAMILIES, SIZES, amplitude, smooth, spectrum, taps

THIRD_LEVELS = (0.10, 0.25, 0.40, 0.60, 1.0, 1.50, 2.0)
DESIGN = 1.50
GRID = 1 << 18


def prediction(
    alpha: float, curve: float, slope: float, order: int, b: float, size: int
) -> float:
    """Midpoint quadrature in frequency with explicit inverse of the nonlinear sweep."""
    v = (np.arange(size) + 0.5) / size
    z = np.minimum(v / alpha, 1)
    q = 2 * z / (1 - curve + np.sqrt((1 - curve) ** 2 + 4 * curve * z))
    strength = abs(amplitude(q, slope)) / np.sqrt(alpha * (1 - curve + 2 * curve * q))
    first = np.minimum(q, np.maximum(1 - (order - 1) * q, 0))
    following = np.minimum(q, np.maximum(1 - order * q, 0))
    weight = (2 * np.sin(pi * v)) ** (-order) / strength ** (order - 1)
    return float(1 - np.mean(first) + np.mean((first - following) * (weight > b)))


def quadratic(alpha: float, order: int, b: float) -> float:
    """Independent closed form using arc endpoints and the integral of each hat."""
    width = (
        asin(min(1.0, alpha ** ((order - 1) / (2 * order)) / (2 * b ** (1 / order))))
        / pi
    )

    def integral(q: float) -> float:
        def ramp(k: int) -> float:
            t = min(q, 1 / k) if k else q
            return t - k * t * t / 2

        return ramp(order - 1) - 2 * ramp(order) + ramp(order + 1)

    base = alpha / 2 if order == 1 else 1 - alpha / (2 * order * (order - 1))
    answer = base
    for lo, hi in ((0.0, width), (1 - width, 1.0)):
        answer += alpha * (integral(min(hi / alpha, 1)) - integral(min(lo / alpha, 1)))
        if order == 1:
            answer += max(hi - max(lo, alpha), 0)
    return answer


def profile(h: int, grid: int) -> np.ndarray:
    """Fourier coefficients at l=-1,...,-H for the order-three half-sweep correction."""
    v = np.arange(grid) / grid
    use = (v > 1 / 8) & (v < 1 / 4)
    x = v[use]
    q = 2 * x
    endpoint = 1 / (1 - np.exp(-2j * pi * x))
    bulk = sqrt(2) * np.exp(1j * pi / 4)
    # The uncorrected three-position Schur term is positive in this phase convention.
    target = -(endpoint**3) / (bulk**2)
    delta = 0.15 * DESIGN
    window = smooth((DESIGN - delta - abs(target)) / delta)
    window *= smooth((q - 0.25) / 0.035) * smooth((0.5 - q) / 0.035)
    symbol = np.zeros(grid, dtype=complex)
    # The auxiliary phase is -v^2 for the half sweep. Two backward steps give +2v^2.
    symbol[use] = window * target * np.exp(4j * pi * h * x * x)
    return np.fft.ifft(symbol)[-1 : -h - 1 : -1]


def control(h: int, original: np.ndarray) -> list:
    """Test the same physical correction with either sign, charging its full tail."""
    extra = profile(h, 64 * h)
    np.testing.assert_allclose(extra, profile(h, 128 * h), rtol=0, atol=1e-11)
    grid = 512 * h
    index = np.arange(h) - h // 2
    cost = float(
        np.max(abs(np.fft.fft(extra, n=grid))) + pi * np.sum(abs(index * extra)) / grid
    )
    rho = exp(-0.1 / (2 * h))
    threshold = (DESIGN - cost) / (h**1.5 * atanh(rho))
    if threshold <= 0:
        raise ArithmeticError("gain budget exceeded")
    raw_rho = exp(-0.1 / h)
    raw = int(np.sum(spectrum(original, raw_rho) > DESIGN / (h**1.5 * atanh(raw_rho))))
    right, wrong = (
        int(np.sum(spectrum(np.r_[original, sign * extra / h**1.5], rho) > threshold))
        for sign in (1, -1)
    )
    return [f"{cost:.9f}", raw, right, wrong]


def levels(alpha: float, curve: float, slope: float) -> list:
    """Choose thresholds for the first six transitions before forming any matrices."""
    values = [(1, 0.25), (1, 1.0), (2, 0.25), (2, 0.6)]
    values.extend((3, b) for b in THIRD_LEVELS)
    for order in (4, 5, 6):
        q = 1 / order
        v = alpha * ((1 - curve) * q + curve * q * q)
        jac = alpha * (1 - curve + 2 * curve * q)
        center = (2 * sin(pi * v)) ** (-order) * (sqrt(jac) / (1 + slope * q)) ** (
            order - 1
        )
        values.append((order, center))
    return values


def run() -> None:
    """Compare each strict floating-point count to the proposed law."""
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(
        [
            "alpha",
            "curve",
            "slope",
            "H",
            "order",
            "b",
            "cut",
            "fraction",
            "limit",
            "cut_minus_H_limit",
            "threshold_margin",
            "gain_cost",
            "raw_upper",
            "return_upper",
            "opposite_upper",
        ]
    )
    for alpha, curve, slope in FAMILIES:
        predictions = {}
        for order, b in levels(alpha, curve, slope):
            args = (alpha, curve, slope, order, b)
            value = prediction(*args, GRID)
            if abs(value - prediction(*args, 2 * GRID)) > 1e-5:
                raise ArithmeticError("quadrature discrepancy")
            if curve == 0:
                exact = quadratic(alpha, order, b)
                if abs(value - exact) > 1e-5:
                    raise ArithmeticError("closed form mismatch")
                value = exact
            predictions[order, b] = value
        for h in SIZES:
            original = taps(h, alpha, curve, slope)
            s = spectrum(original)
            for (order, b), value in predictions.items():
                threshold = b * h ** (-order / 2)
                count = int(np.sum(s > threshold))
                margin = float(np.min(abs(s - threshold)))
                check = [""] * 4
                if order == 3 and b == DESIGN and alpha == 0.5 and h <= 1024:
                    check = control(h, original)
                    if min(check[1:]) < count:
                        raise ArithmeticError("inconsistent state bracket")
                writer.writerow(
                    [
                        alpha,
                        curve,
                        slope,
                        h,
                        order,
                        f"{b:.12g}",
                        count,
                        f"{count / h:.9f}",
                        f"{value:.9f}",
                        f"{count - h * value:.5f}",
                        f"{margin:.6g}",
                        *check,
                    ]
                )
            sys.stdout.flush()


if __name__ == "__main__":
    run()
