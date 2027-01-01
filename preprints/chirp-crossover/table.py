"""Turn the graph diagnostics into the table in the paper."""

import ast
import re
from math import atanh, pi, sqrt
from pathlib import Path

here = Path(__file__).resolve().parent
ratios = (0.5, 1, 2, 3.36, 4, 4.9, 5, 6)
sizes = (24, 48, 72)
counts = {}
predictions = {}
for line in (here / "finite.txt").read_text().splitlines():
    if " predicted " in line:
        key, values = line.split(" predicted ")
        predictions[float(key)] = ast.literal_eval(values)[-1]
    obs = re.match(r"\s*(\d+) g=([\d.]+) counts=(\[.*?\]) ", line)
    if obs:
        D, g = int(obs[1]), float(obs[2])
        row = ast.literal_eval(obs[3])
        assert len(row) == 4 and row == sorted(row)
        assert all(isinstance(x, int) and 0 <= x <= 4 * D for x in row)
        assert (g, D) not in counts
        counts[g, D] = row[-1]

assert counts.keys() == {(g, D) for g in ratios for D in sizes}
rows = []
for g in ratios:
    r = sqrt(max(0, 1 - 2 * g / pi**2))
    mass = r - (2 * g / pi**2) * atanh(r)
    assert abs(mass - predictions[g]) < 5.1e-8
    values = [counts[g, D] / D for D in sizes] + [mass]
    entries = [f"{g:.2f}"] + [f"{v:.4f}" if v else "0" for v in values]
    rows.append(" & ".join(entries) + r"\\")
header = r"""\begin{tabular}{rrrrr}
\toprule
$g$ & $D=24$ & $D=48$ & $D=72$ & Proposed limit\\
\midrule
"""
footer = r"""
\bottomrule
\end{tabular}
"""
(here / "table.tex").write_text(header + "\n".join(rows) + footer)
