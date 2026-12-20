"""Quantize and verify the cut and basis products used in Section 7."""

import hashlib

import numpy as np

B = 1 << 30  # scale for the candidate singular vectors
Pair = tuple[np.ndarray, np.ndarray]


def require(ok: bool, label: str) -> None:
    """Checks also run under python -O."""
    if not ok:
        raise ArithmeticError(label)


def quantize(values: np.ndarray, scale: int, limit: int) -> np.ndarray:
    """Treat the result of rounding as a proposed integer matrix."""
    rounded = np.rint(scale * values)
    require(np.all(np.isfinite(rounded)), "nonfinite proposal")
    require(np.max(abs(rounded)) <= limit * scale, "proposal out of range")
    result = np.ascontiguousarray(rounded, dtype=np.int64)
    require(
        np.min(result) >= -limit * scale and np.max(result) <= limit * scale,
        "integer range",
    )
    return result


def basis(values: np.ndarray) -> Pair:
    """Prove a coarse column bound before any large integer products."""
    result = (quantize(values.real, B, 1), quantize(values.imag, B, 1))
    validate_basis(result, len(values))
    return result


def validate_basis(columns: Pair, n: int) -> None:
    """Enforce range and shape before any squaring, including on archived data."""
    require(n in (1024, 2048), "basis dimension")
    a, b = columns
    for part in (a, b):
        require(part.shape == (n, n) and part.dtype == np.int64, "basis type")
        require(np.min(part) >= -B and np.max(part) <= B, "basis component")
    # Round magnitudes UP to multiples of 2^10. Each coarse component is <= 2^20.
    squares = ((abs(a) + 1023) >> 10) ** 2 + ((abs(b) + 1023) >> 10) ** 2
    require(np.max(squares.sum(axis=0)) <= 2 * (B >> 10) ** 2, "column norm")


def multiply(left: Pair, right: Pair) -> Pair:
    """Exact signed int64 dot products. See Section 7 for the overflow bounds."""
    a, b = (np.ascontiguousarray(c) for c in left)
    c, d = (np.ascontiguousarray(c.T).T for c in right)
    return a @ c - b @ d, a @ d + b @ c


def peak(values: np.ndarray) -> tuple[int, int, int]:
    """Locate one largest-magnitude component, retaining its sign."""
    i, j = np.unravel_index(np.argmax(abs(values)), values.shape)
    return int(i), int(j), int(values[i, j])


def integer_dot(u: np.ndarray, v: np.ndarray) -> int:
    """Recompute a selected dot product with arbitrary-precision Python integers."""
    return sum(int(x) * int(y) for x, y in zip(u, v, strict=True))


def digest(*arrays: np.ndarray) -> str:
    """SHA-256 over real then imaginary arrays of row-major little-endian int64."""
    h = hashlib.sha256()
    for a in arrays:
        h.update(np.ascontiguousarray(a, dtype="<i8").data)
    return h.hexdigest()
