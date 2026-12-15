"""Evaluate the four simultaneous row groups in pulse order."""

from pathlib import Path
import numpy as np


class Stream:
    def __init__(self) -> None:
        with np.load(Path(__file__).with_name("model.npz")) as data:
            self.groups = []
            for j in range(4):
                p = data[f"p{j}"]
                a = data[f"a{j}"].reshape(len(p) + 1, 64, 258)
                self.groups.append((p, a, np.zeros((len(p), 64), complex)))

    def step(self, pulse: np.ndarray) -> np.ndarray:
        """Return one line from a complex vector of length 258."""
        out = []
        for p, a, state in self.groups:
            drive = a @ pulse
            out.append(drive[0] + state.sum(axis=0))
            state *= p[:, None]
            state += drive[1:]
        return np.concatenate(out)


if __name__ == "__main__":
    s = Stream()
    assert sum(x.size for _, _, x in s.groups) == 9024
    x = np.exp(2j * np.pi * np.arange(258) / 257)
    for k in range(5):
        y = s.step(x if k == 0 else np.zeros_like(x))
        target = np.concatenate(
            [
                (a[0] if k == 0 else np.einsum("i,ilq->lq", p ** (k - 1), a[1:])) @ x
                for p, a, _ in s.groups
            ]
        )
        np.testing.assert_allclose(y, target, atol=1e-11, rtol=1e-11)
