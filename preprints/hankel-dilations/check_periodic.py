"""Integer checks for the periodic approximation in Section 2."""

from itertools import product

SHORT_SQUARED = 33
LONG = 8
TOLERANCE = 13


def coefficients(p2: int, q: int) -> tuple[int, int, int]:
    """Return elementary symmetric polynomials of the three squared values."""
    # The only irrational p used here has q = 0, so the mixed term vanishes.
    if q == 0:
        corner_squared = p2 * LONG**2
    else:
        assert p2 == 1
        corner_squared = (LONG - q**2) ** 2
    return (
        p2 + 2 * q**2 + 3 * LONG**2,
        corner_squared + 2 * q**2 * LONG**2 + 3 * LONG**4,
        LONG**6,
    )


def check_bounds() -> list[int]:
    """Verify the cut identity and the two strict level-13 inequalities."""
    assert coefficients(SHORT_SQUARED, 0) == coefficients(1, 4) == (225, 14400, 262144)
    assert (2 * TOLERANCE - 17) ** 2 > SHORT_SQUARED and 2 * TOLERANCE > 17
    assert 1 + 4 + LONG == TOLERANCE
    # Sylvester's criterion on tau^2 I - U^*U.
    first = TOLERANCE**2 - LONG**2
    minors = [1, first]
    for _ in range(3):
        minors.append(
            (first - SHORT_SQUARED) * minors[-1] - LONG**2 * SHORT_SQUARED * minors[-2]
        )
    assert min(minors) > 0
    # Expand the five output blocks, retaining the integer and sqrt(33) parts.
    weights = [0, 1, 2, 2, 1, 0]
    samples = list(zip(weights[1:], weights[:-1], strict=True))
    diagonal = sum(SHORT_SQUARED * u * u + (LONG * v) ** 2 for u, v in samples)
    mixed = sum(2 * LONG * u * v for u, v in samples)
    gap = TOLERANCE**2 * sum(w * w for w in weights) - diagonal
    assert (diagonal, mixed, gap) == (970, 128, 720)
    assert mixed > 0 and SHORT_SQUARED * mixed**2 > gap**2
    return minors[1:]


def check_schedule(d: int, j: int) -> None:
    """Check every phase, including wrap, by tracking live slots and missing links."""
    period = 2 * j * d
    keep = [n % d % j == (n // d // 2) % j for n in range(period)]
    live = sum(keep[-d:])
    peak = 0
    for n in range(period):
        live += keep[n] - keep[n - d]
        peak = max(peak, live)
    assert (d + j - 1) // j <= peak <= d // j + 1, (d, j, peak)
    for n in range(2 * d):
        assert sum(keep[n :: 2 * d]) == 1, (d, j, n)
    if j == d + 1:
        assert peak == 1


def check_addresses() -> None:
    """Compare exact source indices for the paper and the Lean implementation."""
    d, j, slots = 101, 4, 26
    period = 2 * j * d

    def keep(n: int) -> bool:
        return n % d % j == (n // d // 2) % j

    def address(n: int) -> int:
        block, offset = divmod(n, d)
        prior = 25 * block + 2 * (block // 8) + min(block % 8, 2)
        return (prior + offset // 4) % slots

    # Each stored sample is tagged with its input index. The two processors
    # multiply this sample by the same coefficient. Read before overwriting.
    bank = [None] * slots
    live = []
    peak = 0
    written = read = 0
    stop = 13 * period
    for t in range(stop + 3 * d):
        expected = t - d if 0 <= t - d < stop and keep(t - d) else None
        if expected is not None:
            assert live.pop(0) == expected
        due = t - d
        if (due % d - due // 202) % 4 == 0:
            slot = address(due)
            assert bank[slot] == expected
            bank[slot] = None
            read += int(expected is not None)
        else:
            assert expected is None
        if t < stop:
            assert keep(t) == ((t % d - t // 202) % 4 == 0)
            assert address(t + stop) == address(t)
            if keep(t):
                live.append(t)
                slot = address(t)
                assert bank[slot] is None
                bank[slot] = t
                written += 1
        assert sorted(v for v in bank if v is not None) == live
        peak = max(peak, len(live))
    assert not live and written == read == 2626 and peak == slots
    print("Matched", read, "delayed samples over", stop, "inputs, peak", peak)


def main() -> None:
    """Exercise the original pair and complete small periods."""
    print("Positive minors:", check_bounds())
    check_addresses()
    grid = list(product(range(1, 65), range(1, 33)))
    for d, j in grid:
        check_schedule(d, j)
    print(len(grid), "full schedules, d = 1..64, J = 1..32")
    print("Cut identity, strict inequalities, peak storage and chain lengths passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
