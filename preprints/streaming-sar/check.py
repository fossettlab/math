"""Deterministic small-matrix checks for the examples and forecast bound."""
import numpy as np

SIZES = (31, 32, 63, 64, 127, 128, 255, 256)
TAU = 0.05
ATOL = 1e-10


def check(size: int) -> None:
    """Check sharp-cut counts, spatial multiplicities and a finite impulse map."""
    k = np.arange(size)
    lag = k[:, None] + k + 1
    cut = np.where(lag <= size, np.exp(0.5j*np.pi*lag**2/size), 0)/np.sqrt(size)
    u, s, _ = np.linalg.svd(cut)
    spatial = np.exp(4j*np.pi*k[:, None]*k/size)/np.sqrt(size)
    g = np.gcd(2, size)
    expected = np.zeros(size)
    expected[:size//g] = np.sqrt(g)
    np.testing.assert_allclose(np.linalg.svd(spatial, compute_uv=False),
                               expected, atol=ATOL, rtol=0)
    count = np.sum(s > TAU)
    product = np.sum(s[:, None]*expected > TAU)
    assert product == (size//g)*np.sum(s > TAU/np.sqrt(g))
    print(size, count, product, round(product/size**2, 6))
    if size == SIZES[0]:
        basis = u[:, :count]
        projector = basis @ basis.conj().T
        exact = np.zeros_like(cut)
        approx = np.zeros_like(cut)
        loss = np.zeros_like(cut)
        for t in range(2*size):
            error = approx[0]-exact[0]
            loss += np.outer(error.conj(), error)
            exact = np.roll(exact, -1, axis=0)
            approx = np.roll(approx, -1, axis=0)
            exact[-1] = approx[-1] = 0
            if t < size:
                exact[:, t] += cut[:, 0]
                approx[:, t] += cut[:, 0]
            approx = projector @ approx
        diff = approx-exact
        loss += diff.conj().T @ diff
        assert np.linalg.eigvalsh(loss)[-1] <= size*s[count]**2 + ATOL


if __name__ == "__main__":
    print("H scalar_count product_count product_fraction")
    for n in SIZES:
        check(n)
