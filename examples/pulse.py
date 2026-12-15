"""Compare one impulse in the paper's straight-track model with its recurrence."""

import argparse
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "preprints" / "streaming-sar" / "certificate"))
from stream import Stream  # noqa: E402

# Section VII, fixed line-output problem. Frequency phase follows stream.py.
C = 299792458
M = 320
Q = 258
ROWS = 256


def reference(k: int, pulse: np.ndarray) -> np.ndarray:
    """Evaluate the exact-model tap directly in double precision."""
    freq = np.linspace(6e9, 9e9, Q)
    ranges = 30 + np.arange(ROWS) * C / 6e9
    distance = np.hypot(ranges, (M / 2 - k) / 75)
    taps = np.exp(4j * np.pi / C * np.outer(distance, freq))
    return (taps @ pulse) / np.sqrt(Q * (M + 1))


def compare(lag: int, samples: int) -> None:
    """Report storage and compare the two outputs over the reference support."""
    if lag <= 0 or samples <= 0:
        raise ValueError("Lag and sample count must be positive.")
    print("Direct history (complex128 bytes)", lag * samples * np.dtype(complex).itemsize)
    if (lag, samples) != (M, Q):
        print("Storage only. The recurrence and bounds apply only to the paper geometry.")
        return
    model = Stream()
    print("Recurrence history (bytes)", sum(s.nbytes for _, _, s in model.groups))
    print("Fixed coefficients (bytes)", sum(p.nbytes + a.nbytes for p, a, _ in model.groups))
    pulse = np.exp(2j * np.pi * np.arange(Q) / (Q - 1))
    error = energy = 0.0
    for k in range(M + 1):
        exact = reference(k, pulse)
        approx = model.step(pulse if k == 0 else np.zeros_like(pulse))
        error += np.linalg.norm(approx - exact) ** 2
        energy += np.linalg.norm(exact) ** 2
    if not np.isfinite(error + energy) or energy <= 0:
        raise ArithmeticError("Invalid output energy")
    print("Relative output error through last reference line", np.sqrt(error / energy))
    print("Error per input norm over same interval", np.sqrt(error) / np.linalg.norm(pulse))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lag", type=int, default=M)
    parser.add_argument("--samples", type=int, default=Q)
    args = parser.parse_args()
    compare(args.lag, args.samples)
