"""Replay roots, gain, units and counts using integers and the recorded basis residuals."""

import argparse
import hashlib
import json
import struct
from fractions import Fraction as F
from math import factorial, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
H, T, R, G = 1024, 2**26, 2**28, 2**16


def check(test: bool, label: str) -> None:
    if not test:
        raise ArithmeticError(label)


def cosines(n: int, scale: int) -> list[int]:
    """Enclose individual dyadic-angle cosines by half angles, with directed rounding."""
    u = 2**128
    intervals = [(u, u), (-u, -u)]
    while len(intervals) < n:
        old, intervals = intervals, []
        half = len(old)
        for k in range(2 * half):
            lo, hi = old[k % half]
            left = isqrt((u + lo) * (u // 2))
            right = min(u, 1 + isqrt((u + hi) * (u // 2)))
            if half < 2 * k < 3 * half:
                intervals.append((-right, -left))
            else:
                intervals.append((left, right))
    result = []
    for lo, hi in intervals:
        a, b = ((x * scale + u // 2) // u for x in (lo, hi))
        check(a == b, "ambiguous rounding")
        result.append(a)
    check(len(result) == n, "cosine table")
    return result


def original() -> list[tuple[int, int]]:
    """Index by physical lag, deriving sine by a quarter rotation."""
    table = cosines(4 * H, T)
    phase = [((H - k) ** 2) % (4 * H) for k in range(1, H + 1)]
    return [(table[i], table[i - H]) for i in phase]


def packed(x: list[int]) -> bytes:
    return struct.pack(f"<{len(x)}q", *x)


def hash_cut(taps: list[tuple[int, int]]) -> str:
    """Stream the physical-lag rows and their zero padding, one component at a time."""
    h = hashlib.sha256()
    for part in (0, 1):
        data = packed([x[part] for x in taps] + [0] * len(taps))
        for i in range(len(taps)):
            h.update(data[8 * i : 8 * (i + len(taps))])
    return h.hexdigest()


def propose(receipt: dict) -> dict:
    """Optional generation only. The normal replay has no NumPy dependency."""
    import numpy as np

    from critical.certify_2048 import basis, digest
    from hierarchy.check_family import profile

    extra = profile(H, 64 * H) * (T / H)
    tail = [(round(z.real), round(z.imag)) for z in extra]
    first = original()
    data = {"tail": tail}
    for label, taps in (("original", first), ("corrected", first + tail)):
        n = len(taps)
        padded = np.array([complex(a, b) / T for a, b in taps] + [0j] * n)
        mat = np.array([padded[i : i + n] for i in range(n)])
        u, s, vh = np.linalg.svd(mat)
        sha = receipt[label]["sha256"]
        check(digest(*basis(u)) == sha["left"], "left basis changed")
        check(digest(*basis(vh.conj().T)) == sha["right"], "right basis changed")
        data[label] = [round(x * T) for x in s]
        check(hashlib.sha256(packed(data[label])).hexdigest() == sha["diagonal"], label)
    return data


def price(tail: list[tuple[int, int]]) -> F:
    """Direct integer evaluation on the entire grid, with an interpolation charge."""
    table = cosines(G, R)
    mass = sum(abs(a) + abs(b) for a, b in tail)
    check(mass <= T, "coefficient mass")
    curvature = sum(
        (abs(a) + abs(b)) * (j - H // 2) ** 2 for j, (a, b) in enumerate(tail)
    )
    peak = 0
    for k in range(G):
        r = s = 0
        phase = (-k * (H // 2)) % G
        for a, b in tail:
            x, y = table[phase], table[phase - G // 4]
            r += a * x - b * y
            s += b * x + a * y
            phase = (phase + k) % G
        peak = max(peak, r * r + s * s)
    grid = F(isqrt(peak) + 1 + 2 * T, T * R)
    return H * (grid + F(8 * curvature, T * G**2))


def bounds(diag: list[int], record: dict) -> tuple[list[F], list[F]]:
    """Take the recorded Gram and residual tests as premises. Rebuild all endpoints."""
    check(hashlib.sha256(packed(diag)).hexdigest() == record["sha256"]["diagonal"], "S")
    check(all(0 <= x <= 80 * T for x in diag), "proposal range")
    check(set(record["gram_peaks"]) == {"left", "right"}, "Gram records")
    for basis in record["gram_peaks"].values():
        check(set(basis) == {"real", "imag"}, "Gram components")
        for peak in basis.values():
            check(abs(peak[-1]) <= 2**36, "basis bound")
    residual = F(1 + isqrt(record["squared_coarse_sum"]), 2**32)
    check(residual == F(record["residual_frobenius_bound"]), "residual")
    g = F(1, 4096)
    xi = F(3 * H, 5 * T)
    values = sorted((F(x, T) for x in diag), reverse=True)
    return (
        [H * (((1 - g) * s - residual) / (1 + g) - xi) for s in values],
        [H * (((1 + g) * s + residual) / (1 - g) + xi) for s in values],
    )


def replay(receipt: dict, data: dict) -> None:
    """Rebuild both cuts, the gain charge and the seven state brackets."""
    first, tail = original(), data["tail"]
    check(len(tail) == H and (receipt["H"], receipt["T"]) == (H, T), "sizes")
    tc = b"".join(packed([x[k] for x in tail]) for k in range(2))
    check(hashlib.sha256(tc).hexdigest() == receipt["tail_sha256"], "tail")
    for key, taps in (("original", first), ("corrected", first + tail)):
        check(len(data[key]) == len(taps), "diagonal length")
        check(hash_cut(taps) == receipt[key]["sha256"]["cut"], "cut")
    lo, hi = bounds(data["original"], receipt["original"])
    _, later = bounds(data["corrected"], receipt["corrected"])
    cost = price(tail)
    check(cost == F(receipt["scaled_tail_gain_bound"]), "gain")
    check(sum(F(23, 2) ** i / factorial(i) for i in range(25)) > 96 * H - 1, "log")
    factor = F(69, 11)  # Bernoulli gives 12/11, and atanh(rho) < 23/4.
    check(factor == F(receipt["conversion_bound"]), "factor")
    lines = []
    for b in (F(1, 10), F(1, 4), F(2, 5), F(3, 5), F(1), F(3, 2), F(2)):
        lower = H - sum(x <= b for x in lo)
        upper = H - sum(x <= b for x in hi)
        raw = H - sum(x <= b / factor for x in hi)
        better = 2 * H - sum(x <= (b - cost) / factor for x in later)
        used = better if cost < b else ""
        best = min(raw, better) if cost < b else raw
        lines.append(f"{b},{lower},{upper},{raw},{used},{lower},{best}")
    check(lines == receipt["csv"][1:], "table")
    check(lo[998] > F(1, 4) >= lo[999], "999 lower")
    check(
        factor * later[985] + cost <= F(3, 2) < factor * later[984] + cost, "985 upper"
    )
    print("Both cut hashes, stored proposals and all seven rows match.")
    print(f"gain charge = {cost}")
    print(f"original lower endpoint 999 minus 1/4 = {lo[998] - F(1, 4)}")
    print(f"3/2 minus corrected budget at 986 = {F(3, 2) - cost - factor * later[985]}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", action="store_true", help="regenerate proposals")
    rec = json.loads((HERE.parent / "witnesses.json").read_text())
    if parser.parse_args().export:
        print(json.dumps(propose(rec), sort_keys=True, separators=(",", ":")))
    else:
        replay(rec, json.loads((HERE / "proposals.json").read_text()))
