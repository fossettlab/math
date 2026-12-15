"""Check the Lean build reports for all catalogued declarations."""

import re
import sys
from pathlib import Path

CATALOGUE = Path(__file__).resolve().parents[1] / "lean" / "formalization.yaml"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(report: Path) -> None:
    """Require the named proofs and reject unexpected axiom dependencies."""
    catalogue = CATALOGUE.read_text()
    names = re.findall(r"^  \w+: \[(.+)\]$", catalogue, re.M)
    expected = {name for group in names for name in group.split(", ")}
    found = set()
    for name, axioms in re.findall(r"'([\w.]+)' depends on axioms: \[(.*?)\]", report.read_text()):
        if set(axioms.split(", ")) - ALLOWED:
            raise ValueError((name, axioms))
        found.add(name)
    if not expected or found != expected:
        raise ValueError((expected - found, found - expected))
    print("Checked declarations", len(found))


if __name__ == "__main__":
    check(Path(sys.argv[1]))
