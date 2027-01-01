"""Integer check for tau=b/H^(3/2) at H=1024 using the existing inverse-lag verifier."""

import json
import platform
from fractions import Fraction as F
from math import isqrt

import numpy as np

from critical.certify_2048 import B, digest, quantize, require
from hierarchy.check_family import profile
from kappa_one.certify_one import CONVERSION, H, T, cost_bound, enclose, hankel, roots

LEVELS = (F(1, 10), F(1, 4), F(2, 5), F(3, 5), F(1), F(3, 2), F(2))
SCALE = isqrt(H)


def original_taps():
    """Reconstruct the rounded half sweep by integer arithmetic."""
    require(H == 1024 and SCALE**2 == H, "unsupported normalization")
    indices = np.arange(H - 1, -1, -1) ** 2 % (4 * H)
    re, im = roots(4 * H, T)[indices].T
    return re, im


def certificate(tail, enclose_cut=enclose) -> dict:
    """Certify a specified extension, allowing either stored or new bases."""
    re, im = original_taps()
    for part in tail:
        require(part.shape == (H,) and part.dtype == np.int64, "tail type")
        require(np.min(part) >= -T and np.max(part) <= T, "tail component")
    lower, upper, original_record = enclose_cut(hankel((re, im)))
    cost = SCALE * cost_bound(tail)
    require(cost < F(3, 2), "correction too expensive")
    changed = (np.r_[re, tail[0]], np.r_[im, tail[1]])
    _, modified, changed_record = enclose_cut(hankel(changed))
    lines = ["b,cut_lower,cut_upper,raw_upper,corrected_upper,state_lower,state_upper"]
    for b in LEVELS:
        lo = sum(SCALE * x > b for x in lower)
        hi = sum(SCALE * x > b for x in upper)
        raw = sum(SCALE * CONVERSION * x > b for x in upper)
        corrected = None
        if cost < b:
            corrected = sum(SCALE * CONVERSION * x + cost > b for x in modified)
        best = raw if corrected is None else min(raw, corrected)
        require(0 <= lo <= hi <= best <= H, "bracket inconsistency")
        lines.append(
            f"{b},{lo},{hi},{raw},{corrected if corrected is not None else ''},{lo},{best}"
        )
    return {
        "H": H,
        "T": T,
        "B": B,
        "python": platform.python_version(),
        "numpy": np.__version__,
        "machine": platform.machine(),
        "normalization": "H^(3/2)",
        "original": original_record,
        "corrected": changed_record,
        "tail_sha256": digest(*tail),
        "scaled_tail_gain_bound": str(cost),
        "conversion_bound": str(CONVERSION),
        "csv": lines,
    }


def run() -> None:
    """Propose the extension with an FFT and the bases with an SVD."""
    proposed = profile(H, 64 * H) / H
    tail = (quantize(proposed.real, T, 1), quantize(proposed.imag, T, 1))
    print(json.dumps(certificate(tail), indent=2, sort_keys=True))


if __name__ == "__main__":
    run()
