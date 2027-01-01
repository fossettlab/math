"""Integer witnesses for several inverse-lag tolerances on the H=1024 half-sweep."""

import argparse
import json
import platform
from fractions import Fraction as F
from math import factorial, isqrt

import numpy as np

from critical.certify_2048 import (
    B,
    Pair,
    basis,
    digest,
    integer_dot,
    multiply,
    peak,
    quantize,
    require,
    validate_basis,
)
from kappa_one.check_one import correction

H = 1024
T = 1 << 26
GRID = 1 << 16
ROOT = 1 << 28
CONVERSION = F(12, 11) * F(23, 4)
GAMMA = F(1, 4096)
LEVELS = (F(1, 10), F(1, 4), F(2, 5), F(3, 5))


def check_conversion(m: int) -> None:
    """Bound rho^(-2m) atanh(rho) exactly at the actual cut dimension."""
    require(m in (H, 2 * H), "dimension")
    rho = 1 - F(1, 24 * m)
    require(rho ** (2 * m) >= F(11, 12), "radial weight")
    # atanh(rho) = log((1+rho)/(1-rho))/2. All omitted terms are positive.
    exp_lower = sum(F(23, 2) ** j / factorial(j) for j in range(25))
    require(exp_lower > (1 + rho) / (1 - rho), "radial integral")
    require(CONVERSION == F(12, 11) * F(23, 4), "conversion budget")


def roots(size: int, scale: int) -> np.ndarray:
    """Round the positive roots of unity to the requested integer scale."""
    require(size in (4 * H, GRID), "unsupported order")
    unit = 1 << 128
    cosine = 0
    for _ in range(size.bit_length() - 3):
        previous = cosine
        cosine = isqrt((unit + previous) * (unit // 2))
    sine = isqrt((unit - previous) * (unit // 2))
    x, y = unit, 0
    table = []
    for _ in range(size):
        table.append(((x * scale + unit // 2) // unit, (y * scale + unit // 2) // unit))
        x, y = (x * cosine - y * sine) // unit, (x * sine + y * cosine) // unit
    result = np.array(table, dtype=np.int64)
    require(np.max(abs(result)) <= scale, "root range")
    return result


def cost_bound(tail: Pair) -> F:
    """Bound the gain of the exact dyadic correction on and between grid points."""
    a, b = tail
    mass = abs(a) + abs(b)
    require(mass.sum() <= T, "tail mass")
    table = roots(GRID, ROOT)
    j = np.arange(H) - H // 2
    maximum = 0
    for start in range(0, GRID, 512):
        angle = np.multiply.outer(np.arange(start, start + 512), j) % GRID
        re, im = table[angle].transpose(2, 0, 1)
        x, y = re @ a - im @ b, im @ a + re @ b
        maximum = max(
            maximum, max(int(u) ** 2 + int(v) ** 2 for u, v in zip(x, y, strict=True))
        )
    sampled = F(isqrt(maximum) + 1, T * ROOT) + F(2, ROOT)
    interpolation = F(8 * int((mass * j**2).sum()), T * GRID**2)
    return 32 * (sampled + interpolation)


def hankel(taps: Pair) -> Pair:
    """Form a finite cut with integer components in physical lag order."""
    m = len(taps[0])
    k = np.add.outer(np.arange(m), np.arange(m))
    return tuple(np.pad(col, (0, m - 1))[k] for col in taps)


def gram_check(vectors: Pair) -> dict:
    """Use one entrywise bound for both sizes."""
    a, b = vectors
    re, im = multiply((a.T, -b.T), vectors)
    re[np.diag_indices(len(a))] -= B**2
    require(max(np.max(abs(re)), np.max(abs(im))) <= B**2 >> 24, "Gram residual")
    maxima = {"real": peak(re), "imag": peak(im)}
    i, j, value = maxima["real"]
    exact = integer_dot(a[:, i], a[:, j]) + integer_dot(b[:, i], b[:, j])
    require(exact - (i == j) * B**2 == value, "real Gram peak")
    i, j, value = maxima["imag"]
    exact = integer_dot(a[:, i], b[:, j]) - integer_dot(b[:, i], a[:, j])
    require(exact == value, "imaginary Gram peak")
    return maxima


def enclose(matrix: Pair) -> tuple[list[F], list[F], dict]:
    """Return bounds in units of H times the singular value with no assumed SVD accuracy."""
    check_conversion(len(matrix[0]))
    require(max(np.max(abs(c)) for c in matrix) <= T, "matrix entry")
    u, s, vh = np.linalg.svd((matrix[0] + 1j * matrix[1]) / T)
    x, y = basis(u), basis(vh.conj().T)
    diag = quantize(s, T, 80)
    return verify_enclosure(matrix, x, y, diag)


def verify_enclosure(
    matrix: Pair, x: Pair, y: Pair, diag: np.ndarray
) -> tuple[list[F], list[F], dict]:
    """Enclose every singular value using only verified integer proposals."""
    n = len(matrix[0])
    check_conversion(n)
    for part in matrix:
        require(part.dtype == np.int64 and part.shape == (n, n), "cut type")
        require(np.min(part) >= -T and np.max(part) <= T, "cut entry")
    validate_basis(x, n)
    validate_basis(y, n)
    require(diag.shape == (n,) and diag.dtype == np.int64, "diagonal type")
    require(np.min(diag) >= 0 and np.max(diag) <= 80 * T, "diagonal range")
    record = {
        "sha256": {
            "cut": digest(*matrix),
            "left": digest(*x),
            "right": digest(*y),
            "diagonal": digest(diag),
        },
        "gram_peaks": {"left": gram_check(x), "right": gram_check(y)},
        "residual_peaks": {},
    }
    squares = 0
    for part, actual, factor in zip(
        ("real", "imag"), multiply(matrix, y), x, strict=True
    ):
        require(np.max(abs(actual)) <= 47 * T * B, "product range")
        difference = actual - factor * diag
        i, j, value = peak(difference)
        if part == "real":
            exact = integer_dot(matrix[0][i], y[0][:, j]) - integer_dot(
                matrix[1][i], y[1][:, j]
            )
        else:
            exact = integer_dot(matrix[0][i], y[1][:, j]) + integer_dot(
                matrix[1][i], y[0][:, j]
            )
        require(exact - int(factor[i, j]) * int(diag[j]) == value, "residual peak")
        record["residual_peaks"][part] = (i, j, value)
        error = abs(difference)
        require(np.max(error) <= T * B >> 16, "residual range")
        coarse = (error + (1 << 24) - 1) >> 24
        squares += int((coarse**2).sum())
    residual = F(isqrt(squares) + 1, (T * B) >> 24)
    rounding = F(3 * H, 5 * T)
    g = GAMMA
    values = sorted((F(int(t), T) for t in diag), reverse=True)
    lower = [32 * ((v * (1 - g) - residual) / (1 + g) - rounding) for v in values]
    upper = [32 * ((v * (1 + g) + residual) / (1 - g) + rounding) for v in values]
    record["residual_frobenius_bound"] = str(residual)
    record["squared_coarse_sum"] = squares
    return lower, upper, record


def run(receipt: bool = False) -> None:
    """Test the original Hankel matrix and one causal extension at the largest b."""
    indices = np.arange(H - 1, -1, -1) ** 2 % (4 * H)
    re, im = roots(4 * H, T)[indices].T
    lower, upper, original_record = enclose(hankel((re, im)))
    b_max = max(LEVELS)
    # Floating point proposes the extra taps. All subsequent bounds use these integers.
    proposed = correction(H, float(b_max), 64 * H) / 32
    tail = (quantize(proposed.real, T, 1), quantize(proposed.imag, T, 1))
    cost = cost_bound(tail)
    require(cost <= F(44, 100), "tail gain")
    changed = (np.r_[re, tail[0]], np.r_[im, tail[1]])
    _, corrected, changed_record = enclose(hankel(changed))
    lines = ["b,cut_lower,cut_upper,raw_upper,corrected_upper,state_lower,state_upper"]
    for b in LEVELS:
        lo = sum(x > b for x in lower)
        hi = sum(x > b for x in upper)
        raw = sum(CONVERSION * x > b for x in upper)
        plus = (
            sum(CONVERSION * x + F(44, 100) > b for x in corrected)
            if b == b_max
            else None
        )
        best = min(raw, plus) if plus is not None else raw
        require(lo <= hi <= best <= H, "inconsistent bracket")
        lines.append(
            f"{b},{lo},{hi},{raw},{plus if plus is not None else ''},{lo},{best}"
        )
    if receipt:
        report = {
            "H": H,
            "T": T,
            "B": B,
            "python": platform.python_version(),
            "numpy": np.__version__,
            "machine": platform.machine(),
            "original": original_record,
            "corrected": changed_record,
            "tail_sha256": digest(*tail),
            "scaled_tail_gain_bound": str(cost),
            "csv": lines,
        }
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        print("\n".join(lines))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--receipt",
        action="store_true",
        help="print a detailed JSON record instead of CSV",
    )
    run(parser.parse_args().receipt)
