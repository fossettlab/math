"""Render the half-sweep law and transcribe the verified brackets for the paper."""

import csv
import json
import math
from fractions import Fraction
from pathlib import Path

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

HERE = Path(__file__).resolve().parent
RECORD = HERE / "hierarchy" / "witnesses.json"
INK = "#142e43"
TEAL = "#00776e"
RUST = "#b84213"
RULE = "#d2dce0"
MUTED = "#426077"


def plateau(j: int) -> float:
    """Return the fraction of state for the quadratic half sweep."""
    return 0.25 if j == 0 else 1 - 1 / (4 * j * (j + 1))


def third(b: float) -> float:
    """Evaluate the two branches in the paper with clipping at both ends."""
    if b <= 1 / (4 * math.sqrt(2)):
        return plateau(3)
    q = max(0.25, 2 * math.asin((16 * b) ** (-1 / 3)) / math.pi)
    if q <= 1 / 3:
        return plateau(2) + (q - 0.25) ** 2
    return plateau(3) - (0.5 - q) ** 2 / 2


def label(
    c: Canvas,
    x: float,
    y: float,
    text: str,
    size: float = 9,
    color: str = MUTED,
    align: str = "center",
    bold: bool = False,
) -> None:
    """Place vector text in points at a given anchor."""
    c.setFillColor(HexColor(color))
    c.setFont("Helvetica-Bold" if bold else "Helvetica", size)
    method = {
        "center": c.drawCentredString,
        "right": c.drawRightString,
        "left": c.drawString,
    }
    method[align](x, y, text)


def line(
    c: Canvas,
    x1: float,
    y1: float,
    x2: float,
    y2: float,
    color: str = RULE,
    w: float = 0.5,
) -> None:
    """Draw one stroke in page coordinates."""
    c.setLineWidth(w)
    c.setStrokeColor(HexColor(color))
    c.line(x1, y1, x2, y2)


def panels(c: Canvas, h: int, rows: list[dict[str, str]]) -> None:
    """Draw distinct axes for asymptotic savings and finite cut counts."""
    label(c, 2, 207, "A    Fraction of delay-line memory saved", 11, INK, "left", True)
    label(
        c, 2, 191, "Limiting fraction between transitions, log scale", 9, MUTED, "left"
    )
    left, right, y0, y1 = 37, 244, 39, 171
    for j, ratio in enumerate(("3/4", "1/8", "1/24", "1/48", "1/80")):
        fraction = 1 - plateau(j)
        assert abs(fraction - float(Fraction(ratio))) < 1e-14
        y = y0 + (y1 - y0) * math.log(fraction * 80) / math.log(60)
        label(c, left - 6, y - 3, ratio, align="right")
        line(c, left, y, right, y)
        x = left + (right - left) * j / 5
        z = left + (right - left) * (j + 1) / 5
        line(c, x + 2, y, z - 2, y, TEAL, 2.5)
        if j:
            previous = y0 + (y1 - y0) * math.log((1 - plateau(j - 1)) * 80) / math.log(
                60
            )
            line(c, x, y, x, previous, MUTED, 0.55)
        label(c, x, 21, f"{j / 2:g}")
    label(c, right, 21, "2.5")
    label(c, (left + right) / 2, 3, "Accuracy exponent", 10, INK)

    left, right = 319, 539
    label(c, 282, 207, "B    Third transition", 11, INK, "left", True)
    label(
        c,
        282,
        191,
        f"Cut singular values above tolerance at H = {h:,}",
        9,
        MUTED,
        "left",
    )

    def px(b: float) -> float:
        return left + (right - left) * b / 2

    def py(count: float) -> float:
        return y0 + (y1 - y0) * (count - 980) / 25

    for tick in range(980, 1006, 5):
        line(c, left, py(tick), right, py(tick))
        label(c, left - 6, py(tick) - 3, str(tick), align="right")
    for i in range(5):
        label(c, px(i / 2), 21, f"{i / 2:g}")
    label(c, (left + right) / 2, 3, "Tolerance coefficient b", 10, INK)
    curve = c.beginPath()
    curve.moveTo(px(0), py(h * third(0)))
    for i in range(1, 1001):
        curve.lineTo(px(i / 500), py(h * third(i / 500)))
    c.setLineWidth(2)
    c.setStrokeColor(HexColor(TEAL))
    c.drawPath(curve)
    for row in rows:
        x = px(float(Fraction(row["b"])))
        lo, hi = (py(int(row[key])) for key in ("cut_lower", "cut_upper"))
        if lo == hi:
            c.setFillColor(HexColor(RUST))
            c.circle(x, lo, 2.5, stroke=0, fill=1)
        else:
            line(c, x, lo, x, hi, RUST, 1.8)
            for y in (lo, hi):
                line(c, x - 2.8, y, x + 2.8, y, RUST, 1.6)
    line(c, 432, 158, 445, 158, TEAL, 2)
    label(c, 451, 155, "Scaled limit", 9, INK, "left")
    line(c, 438, 139, 438, 146, RUST, 1.8)
    for y in (139, 146):
        line(c, 435, y, 441, y, RUST, 1.6)
    label(c, 451, 139, "Finite enclosure", 9, INK, "left")


def write_table(rows: list[dict[str, str]]) -> None:
    """Copy every original and corrected bound, preserving unavailable values."""
    lines = [r"\newcommand{\certificateRows}{%"]
    for row in rows:

        def interval(lo: str, hi: str) -> str:
            return lo if lo == hi else f"{lo}--{hi}"

        b = Fraction(row["b"])
        assert float(b) == float(f"{float(b):.2f}")
        cut = interval(row["cut_lower"], row["cut_upper"])
        state = interval(row["state_lower"], row["state_upper"])
        corrected = row["corrected_upper"] or r"\textemdash"
        lines.append(
            " & ".join([f"{float(b):.2f}", cut, row["raw_upper"], corrected, state])
            + r" \\"
        )
    lines.append("}")
    (HERE / "bounds.tex").write_text("\n".join(lines) + "\n", encoding="ascii")


def main() -> None:
    """Regenerate the two exhibits using the archived integer receipt."""
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    receipt = json.loads(RECORD.read_text())
    h = receipt["H"]
    rows = list(csv.DictReader(receipt["csv"]))
    assert h == 1024 and len(rows) == 7
    assert int(rows[1]["state_lower"]) - int(rows[5]["state_upper"]) == 14
    assert abs(third(1.5) - 23 / 24) < 1e-14
    with (RECORD.parent / "counts.csv").open() as table:
        checks = {
            Fraction(row["b"]): float(row["limit"])
            for row in csv.DictReader(table)
            if int(row["H"]) == h
            and int(row["order"]) == 3
            and float(row["alpha"]) == 0.5
            and float(row["curve"]) == 0
            and float(row["slope"]) == 0
        }
    assert set(checks) == {Fraction(row["b"]) for row in rows}
    assert (
        abs(
            third(0.25)
            - (47 / 48 - (0.5 - 2 * math.asin(4 ** (-1 / 3)) / math.pi) ** 2 / 2)
        )
        < 1e-14
    )
    assert all(abs(third(float(b)) - f) <= 5.01e-10 for b, f in checks.items())
    c = Canvas(str(HERE / "half-sweep.pdf"), pagesize=(548, 222), invariant=1)
    c.setTitle("Half-sweep limits and finite cut enclosures")
    c.setAuthor("")
    panels(c, h, rows)
    c.showPage()
    c.save()
    write_table(rows)


if __name__ == "__main__":
    main()
