#!/usr/bin/env bash
# With no argument verify the in-tree proof. An archived checkout selects Lean 4.28.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
report=$(mktemp)
trap 'rm -f "$report"' EXIT
if [[ $# == 0 ]]; then
    cd "$here/.."
    lake build FiniteTheorem SphereAntipodes
    lake env lean topology/Unconditional.lean 2>&1 | tee "$report"
else
    cd "${1:?Provide the HamSandwich checkout path}"
    revision=76202dbbb6610ffcebbccfbf7a56f833a4c2a376
    test "$(git rev-parse HEAD)" = "$revision"
    test -z "$(git status --porcelain --untracked-files=normal)"
    lake build HamSandwich.SphereOddDegree.BorsukUlam
    lake env bash "$here/check.sh" 2>&1 | tee "$report"
fi
python3 - "$report" <<'PY'
from pathlib import Path
import re
import sys

report = Path(sys.argv[1]).read_text()
required = {"Forecast.real_antipodes", "Forecast.continuous_state_bound", "Forecast.finite_upper"}
seen = set()
for theorem, deps in re.findall(r"'([\w.]+)' depends on axioms: \[(.*?)\]", report):
    if set(deps.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"Unexpected dependencies for {theorem}: {deps}")
    seen.add(theorem)
if required - seen:
    raise SystemExit(f"Missing declarations: {required - seen}")
print("Checked the sphere theorem and both finite bounds.")
PY
