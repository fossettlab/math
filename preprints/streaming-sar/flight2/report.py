"""Generate the paired RVR comparison from both sets of traces."""
import json
import math
from pathlib import Path
from statistics import median

ROOT = Path(__file__).resolve().parent


def rows(host: str, prefix: str, mode: str) -> list[str]:
    """Validate cases, pair within repetitions and format table rows."""
    data = json.loads((ROOT / f"{prefix}{mode}.json").read_text())
    assert data["shape"] == [1999, 1800]
    assert len(set(data["ids"])) == len(data["ids"]) == 64
    times = {(r["case"], r["repeat"]): r["total"] for r in data["times"]}
    assert len(times) == len(data["times"]) == 64
    assert all(math.isfinite(t) and t > 0 for t in times.values())
    result = []
    for n in (2048, 4096, 16384):
        cases = [f"{n}-{method}" for method in ("full", "thin")]
        metrics = [data["metrics"][k] for k in cases]
        assert all(m["peak"] == m["reference_peak"] == 907 for m in metrics)
        a, b = [100 * m["error"] for m in metrics]
        assert all(math.isfinite(v) for v in (a, b))
        if n == 2048:
            print(host, mode, n, a, b)
            continue
        x, y = [[times[k, i] for i in range(16)] for k in cases]
        gains = [100 * (1 - v / u) for u, v in zip(x, y, strict=True)]
        wins = sum(g > 0 for g in gains)
        print(host, mode, n, min(gains), median(gains), max(gains), wins)
        label = "A" if mode == "au2" else "R"
        result.append(
            f"{host} & {label} & {n} & {a:.5f} & {b:.5f} & "
            f"{median(x):.1f} & {median(y):.1f} & {median(gains):.1f} & {wins}"
            + r" \\"
        )
    return result


if __name__ == "__main__":
    table = []
    for cpu, base in (("Arm", ""), ("Xeon", "xeon-")):
        for convention in ("au2", "reader"):
            table.extend(rows(cpu, base, convention))
    (ROOT / "paired.tex").write_text("\n".join(table) + "\n")
