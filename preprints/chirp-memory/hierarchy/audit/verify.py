"""Recheck Section 7 from integer inputs, without a fresh SVD or FFT."""

import argparse
import json
from pathlib import Path

import numpy as np

from critical.certify_2048 import Pair, basis, digest, require
from hierarchy.certify_three import certificate, original_taps
from kappa_one.certify_one import H, T, hankel, verify_enclosure

HERE = Path(__file__).resolve().parent
NAMES = {H: "original", 2 * H: "corrected"}


def integer_array(values: list, shape: tuple) -> np.ndarray:
    a = np.asarray(values)
    require(a.shape == shape and a.dtype == np.int64, "integer array")
    return a


def read_basis(path: Path, n: int) -> Pair:
    """The archive uses signed 32-bit components, widened before arithmetic."""
    with np.load(path, allow_pickle=False) as archive:
        a, b = archive["real"], archive["imag"]
    for v in (a, b):
        require(v.shape == (n, n) and v.dtype == np.dtype("<i4"), "stored basis")
    return a.astype(np.int64), b.astype(np.int64)


def regenerate(folder: Path, tail: Pair, record: dict) -> None:
    """Optional, platform-dependent reconstruction. Never overwrite the archive."""
    folder.mkdir(parents=True, exist_ok=True)
    re, im = original_taps()
    for n, key in NAMES.items():
        taps = (re, im) if n == H else (np.r_[re, tail[0]], np.r_[im, tail[1]])
        a, b = hankel(taps)
        u, _, vh = np.linalg.svd((a + 1j * b) / T)
        for side, columns in (("left", u), ("right", vh.conj().T)):
            x, y = basis(columns)
            require(digest(x, y) == record[key]["sha256"][side], f"{key} {side} hash")
            dst = folder / f"{key}-{side}.npz"
            np.savez_compressed(dst, real=x.astype("<i4"), imag=y.astype("<i4"))
            require(digest(*read_basis(dst, n)) == digest(x, y), "storage round trip")
            print(dst.name, digest(x, y))


def verify(tail: Pair, data: dict, record: dict) -> None:
    def archived(matrix: Pair):
        n = len(matrix[0])
        key = NAMES[n]
        x = read_basis(HERE / f"{key}-left.npz", n)
        y = read_basis(HERE / f"{key}-right.npz", n)
        diagonal = integer_array(data[key], (n,))
        return verify_enclosure(matrix, x, y, diagonal)

    # Compare all numerical outputs, including hashes, without requiring the
    # verifying machine to share the generator's platform and version strings.
    result = json.loads(json.dumps(certificate(tail, archived)))
    for field in ("python", "numpy", "machine"):
        result.pop(field)
        record.pop(field)
    require(result == record, "archived certificate mismatch")
    print("Integer cuts, both pairs of bases, residuals and gain verified.")
    print(*result["csv"], sep="\n")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--regenerate", action="store_true", help="write bases to build/"
    )
    record = json.loads((HERE.parent / "witnesses.json").read_text())
    data = json.loads((HERE / "proposals.json").read_text())
    values = integer_array(data["tail"], (H, 2))
    require(np.min(values) >= -T and np.max(values) <= T, "tail range")
    tail = (values[:, 0], values[:, 1])
    if parser.parse_args().regenerate:
        regenerate(HERE.parents[1] / "build", tail, record)
    else:
        verify(tail, data, record)


if __name__ == "__main__":
    main()
