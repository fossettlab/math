"""Check local links and reproduce archived results in a temporary directory."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "preprints" / "streaming-sar"


def links() -> None:
    """Check all local Markdown paths in the publication tree."""
    for md in ROOT.rglob("*.md"):
        if ".lake" in md.parts or ".git" in md.parts:
            continue
        for target in re.findall(r"\]\(([^)]+)\)", md.read_text()):
            if target.startswith(("http:", "https:", "#")):
                continue
            path = (md.parent / target.split("#")[0]).resolve()
            if not path.is_relative_to(ROOT) or not path.exists():
                raise ValueError(f"Broken link in {md.relative_to(ROOT)} to {target}")


def check_inputs() -> None:
    """Verify hashes of numerical witnesses and code used in the certificate."""
    base = PAPER / "certificate"
    for item in (base / "SHA256SUMS").read_text().splitlines():
        digest, name = item.split()
        if hashlib.sha256((base / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Checksum mismatch for {name}")


def run(tmp: Path, program: str, *args: Path) -> None:
    """Run only in the disposable copy with assertions enabled."""
    env = dict(
        os.environ,
        OPENBLAS_NUM_THREADS="1",
        VECLIB_MAXIMUM_THREADS="1",
        OMP_NUM_THREADS="1",
        MKL_NUM_THREADS="1",
    )
    env.pop("PYTHONOPTIMIZE", None)
    subprocess.run([sys.executable, "-B", program, *args], check=True, cwd=tmp, env=env)


def match(tmp: Path, relative: str) -> None:
    """Require an exact match for published tables."""
    if (tmp / relative).read_bytes() != (PAPER / relative).read_bytes():
        raise ValueError(f"Different output in {relative}")
    print("Matched", relative)


def verify(tmp: Path, data: Path | None, study: bool) -> None:
    """Regenerate tabular results and optionally replay measured records."""
    for directory in ("native", "flight2", "study", "certificate"):
        shutil.copytree(PAPER / directory, tmp / directory)
    for output in (
        "native/paired.tex",
        "flight2/paired.tex",
        "study/counts.dat",
        "study/forecast.tex",
        "native/lines.json",
    ):
        (tmp / output).unlink()
    for directory in ("native", "flight2"):
        run(tmp, f"{directory}/report.py")
        match(tmp, f"{directory}/paired.tex")
    if study:
        run(tmp, "study/experiment.py")
        run(tmp, "study/forecast.py")
        match(tmp, "study/forecast.tex")

        def counts(base: Path) -> list[list[str]]:
            return [
                row.split()[:4]
                for row in (base / "study/counts.dat").read_text().splitlines()
            ]

        if counts(tmp) != counts(PAPER):
            raise ValueError("Singular counts differ")
        print("Matched all singular counts")
    if data is not None:
        run(tmp, "native/lines.py", data.resolve())
        replay = json.loads((tmp / "native/lines.json").read_text())
        if replay != json.loads((PAPER / "native/lines.json").read_text()):
            raise ValueError(f"Replay differs from archive. Measured {replay}")
        print("Matched both recorded line replays")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, help="Directory of six pinned radar files")
    parser.add_argument(
        "--study", action="store_true", help="Repeat scalar experiments"
    )
    options = parser.parse_args()
    links()
    check_inputs()
    with tempfile.TemporaryDirectory() as folder:
        verify(Path(folder), options.data, options.study)
