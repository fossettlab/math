"""Cut counts at fixed and shrinking absolute thresholds for two clocks."""
from pathlib import Path
import numpy as np
from numpy.polynomial.legendre import leggauss

ROOT = Path(__file__).resolve().parent
SIZES = (32, 64, 128, 256, 512, 1024, 2048)
TAU = 0.05
B = 0.25
EPS = 0.25
ALPHA = 0.5


def volume(order: int) -> float:
    """Integrate the varying-clock density on the unit cut at time zero."""
    nodes, weights = leggauss(order)
    x = (nodes+1)/2
    return float(ALPHA * weights @ ((1+EPS*np.cos(x)) *
                                    (1-x+EPS*np.sin(1-x))) / 2)


def spectrum(size: int, amplitude: float) -> np.ndarray:
    """Compute singular values at the cut following time zero."""
    t = np.arange(size)/size
    a = t + 1/size
    d = (a+amplitude*np.sin(a))[:, None]+(t+amplitude*np.sin(t))
    cut = np.exp(1j*np.pi*ALPHA*size*d**2)/np.sqrt(size)
    cut[np.add.outer(np.arange(size), np.arange(size)) >= size] = 0
    return np.linalg.svd(cut, compute_uv=False)


def main() -> None:
    """Record every count, threshold margin and reference volume."""
    ref = volume(64)
    np.testing.assert_allclose(ref, volume(128), rtol=0, atol=1e-13)
    lines = ["H scalar endpoint varying volume margin"]
    for size in SIZES:
        s, v = (spectrum(size, a) for a in (0, EPS))
        thresholds = (s-TAU, s-B/np.sqrt(size), v-TAU)
        if not np.isfinite(thresholds).all():
            raise ArithmeticError(size)
        counts = [int(np.sum(x > 0)) for x in thresholds]
        margin = np.abs(thresholds).min()
        row = " ".join(map(str, [size, *counts, ref, margin]))
        print(row, flush=True)
        lines.append(row)
    (ROOT/"counts.dat").write_text("\n".join(lines)+"\n")


if __name__ == "__main__":
    main()
