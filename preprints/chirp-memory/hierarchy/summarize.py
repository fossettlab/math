"""Check the recorded tables and the closed quadratic formula in the chirp paper."""

import csv
import json
from math import asin, exp, isclose, pi, sin, sqrt
from pathlib import Path

from hierarchy.check_family import FAMILIES, SIZES, levels, quadratic

HERE = Path(__file__).resolve().parent


def closed(alpha: float, order: int, b: float) -> float:
    """Integrate the two linear pieces on the increasing half of the sine."""
    if order < 3:
        raise ValueError("two arcs may be needed")
    lo, hi = 1 / (order + 1), 1 / (order - 1)
    arc = alpha ** ((order - 1) / (2 * order)) / (2 * b ** (1 / order))
    u = min(hi, max(lo, asin(min(arc, 1)) / (pi * alpha)))
    if u <= 1 / order:
        base = 1 - alpha / (2 * order * (order - 1))
        return base + alpha * (order + 1) * (u - lo) ** 2 / 2
    top = 1 - alpha / (2 * order * (order + 1))
    return top - alpha * (order - 1) * (hi - u) ** 2 / 2


def curves() -> None:
    """Compare the clipped formula to both-arc integration at and around the step."""
    errors = []
    for alpha, curve, slope in FAMILIES:
        if curve or slope:
            continue
        for order in range(3, 33):
            lo, mid, hi = 1 / (order + 1), 1 / order, 1 / (order - 1)
            values = [
                alpha ** ((order - 1) / 2) / (2 * sin(pi * alpha * q)) ** order
                for q in (lo, mid, hi)
            ]
            center = values[1]
            values.extend(center * exp(k / 8) for k in range(-16, 17))
            for b in values:
                errors.append(abs(closed(alpha, order, b) - quadratic(alpha, order, b)))
    if max(errors) > 1e-12:
        raise ArithmeticError("curve discrepancy")
    print(f"closed form vs both arcs: {len(errors)} levels, max {max(errors):.3g}")


def half_sweep() -> None:
    """Compare the printed first curve to the general two-arc integral."""
    for b in [0.5, sqrt(0.5)] + [2 ** (i / 16) for i in range(-80, 81)]:
        t = asin(min(1, 1 / (2 * b))) / pi
        first = 0.25 + t + 2 * max(t - 0.25, 0) ** 2
        assert isclose(first, quadratic(0.5, 1, b), abs_tol=1e-14, rel_tol=0)
    print("First transition checked at 163 levels.")


def run() -> None:
    """Reproduce the table statistics and check the shared witness."""
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    half_sweep()
    curves()
    with (HERE / "counts.csv").open() as stream:
        rows = list(csv.DictReader(stream))
    wanted = {
        (a, c, s, h, j, f"{b:.12g}")
        for a, c, s in FAMILIES
        for h in SIZES
        for j, b in levels(a, c, s)
    }
    for row in rows:
        a, c, s = (float(row[key]) for key in ("alpha", "curve", "slope"))
        h, j = int(row["H"]), int(row["order"])
        wanted.remove((a, c, s, h, j, row["b"]))
        if c == 0 and j >= 3:
            predicted = closed(a, j, float(row["b"]))
            if abs(predicted - float(row["limit"])) > 1e-9:
                raise ArithmeticError("stored quadratic limit")
    if wanted:
        raise ArithmeticError("missing levels")
    for group in (rows, [r for r in rows if r["order"] == "3"]):
        worst = max(abs(float(r["cut_minus_H_limit"])) for r in group)
        margin = min(float(r["threshold_margin"]) for r in group)
        print(
            f"{len(group)} rows, max absolute difference {worst}, min margin {margin}"
        )

    one = json.loads((HERE.parent / "kappa_one/witnesses.json").read_text())
    three = json.loads((HERE / "witnesses.json").read_text())
    if one["original"] != three["original"]:
        raise ArithmeticError("different original witnesses")
    bounds = {r["b"]: r for r in csv.DictReader(three["csv"])}
    gap = int(bounds["1/4"]["state_lower"]) - int(bounds["3/2"]["state_upper"])
    products = json.loads((HERE / "products.json").read_text())
    checked = sum(2 * p["n"] ** 2 for v in products.values() for p in v["products"])
    if (
        gap != 14
        or checked != 62_914_560
        or not all(p["same_receipt"] for p in products.values())
    ):
        raise ArithmeticError("archived comparison")
    print(
        f"at least {gap} additional coordinates, {checked} product components on record"
    )


if __name__ == "__main__":
    run()
