"""Finite input operator test with an infinite-tail energy majorant."""
from pathlib import Path
from math import erfc, ceil, sqrt
import numpy as np

SIZES = (32, 64, 128, 256, 512)
BUDGET = 0.25
ROOT = Path(__file__).resolve().parent


def run(h: int, taper: bool) -> str:
    """Bound the norm for arbitrary h-sample drives, including the output tail."""
    w = 0.15*sqrt(h)
    length = h+ceil(6*w) if taper else h
    weights = np.array([0.5*erfc((k-h-0.5)/(sqrt(2)*w)) if taper else 1.
                        for k in range(1, length+1)])
    cost = np.sum(abs(weights-(np.arange(length)<h)))/sqrt(h)
    lag = np.add.outer(np.arange(length), np.arange(length))+1
    full = np.where(lag <= h, np.exp(0.5j*np.pi*lag**2/h), 0)/np.sqrt(h)
    target = np.pad(weights,(1,length))[lag]*np.exp(0.5j*np.pi*lag**2/h)/sqrt(h)
    u, s, _ = np.linalg.svd(target)
    m = int(np.sum(s > (BUDGET-cost)/sqrt(length)))
    basis = u[:, :m]
    transition = basis[:-1].conj().T @ basis[1:]
    state = basis.conj().T @ target[:, 0]
    error = np.zeros(2*h, dtype=complex)
    states = np.empty((m, h), dtype=complex)
    for k in range(1, 2*h+1):
        if k < 2*h:
            error[k] = basis[0] @ state
            if k <= h:
                error[k] -= full[k-1, 0]
        if k > h:
            states[:, 2*h-k] = state
        state = transition @ state
    idx = np.arange(2*h)[:, None] - np.arange(h)
    drive = np.where(idx >= 0, error[idx], 0)
    gram = drive.conj().T @ drive
    measured = np.sqrt(np.linalg.eigvalsh(gram)[-1])
    upper = np.sqrt(np.linalg.eigvalsh(gram+states.conj().T@states)[-1])
    bound = cost+(sqrt(length)*s[m] if m < length else 0.)
    assert upper <= bound+1e-10 and bound <= BUDGET+1e-10
    mode = "Smooth" if taper else "Sharp"
    return f"{h} & {mode} & {m} & {measured:.5f} & {upper:.5f} & {bound:.5f}" + r" \\"


if __name__ == "__main__":
    (ROOT/"forecast.tex").write_text("\n".join(run(h, t) for h in SIZES for t in [False, True])+"\n")
