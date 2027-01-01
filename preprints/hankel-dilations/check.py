"""Check the finite table exactly and the sine identities numerically."""

import sys
from fractions import Fraction
from math import cos, isclose, pi, sin, sqrt
from pathlib import Path

TABLE = Path(__file__).resolve().parent / "finite.tex"


def minors(j: int, level: Fraction, first: int) -> list[Fraction]:
    """Leading minors of level^2 I minus the upper or lower Gram matrix."""
    t = level**2
    values = [Fraction(1), t - first]
    for _ in range(2, j + 1):
        values.append((t - 97) * values[-1] - 2112 * values[-2])
    return values[1:]


def exact_table() -> str:
    """The first level uses the single-cut bound. The next five use both tests."""
    d = 101
    initial = 11
    assert 8 <= initial and (2 * initial - 17) ** 2 < 33
    results = [d]
    levels = ["11.5", "12.5", "13", "13.25", "13.375"]
    for j, t in enumerate(levels, start=2):
        level = Fraction(t)
        assert min(minors(j, level, 64)) > 0
        assert minors(j, level, 97)[-1] < 0
        assert (2 * level - 17) ** 2 > 33 and (level - 8) ** 2 < 33
        assert d % j
        results.append(d // j + 1)
    assert results == [101, 51, 34, 26, 21, 17]
    print("Exact minima at d=101:", results)
    cut = [d, *([0] * len(levels))]
    rows = [
        r" \tau & " + " & ".join([str(initial), *levels]),
        r" \midrule" + "\n" + r" n_{A_{101}} &" + "&".join(map(str, cut)),
        r" m_{A_{101}}=m_{A_{101}}^{\per} &" + "&".join(map(str, results)),
        r" m_{A_{101}}^{\lin} &" + "&".join([str(d)] * len(results)),
    ]
    body = "".join(row + r" \\" + "\n" for row in rows)
    return r"\newcommand{\finiteRows}{%" + "\n" + body + "}\n"


def weights() -> None:
    """Exercise the zero-extended sine, including shifts beyond its support."""
    for size in range(2, 65):
        theta = pi / (size + 1)
        w = [sqrt(2 / (size + 1)) * sin((t + 1) * theta) for t in range(size)]
        for k in range(size + 4):
            rho = sum(w[i] * w[i - k] for i in range(k, size))
            if k <= 1:
                assert isclose(rho, cos(k * theta), abs_tol=1e-13)
            assert -1e-13 <= 1 - rho <= k**2 * theta**2 / 2 + 1e-13
    print("Sine correlations checked for lengths 2 through 64.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    if sys.argv[1:] == ["--table"]:
        TABLE.write_text(exact_table(), encoding="ascii")
    else:
        assert TABLE.read_text(encoding="ascii") == exact_table()
        weights()
