"""Recompute every Gram and matrix-times-basis entry by a second arithmetic path."""

import io
import json
from collections.abc import Callable
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import patch

import numpy as np

from critical.certify_2048 import B, Pair, digest, multiply, require
from hierarchy import certify_three
from kappa_one import certify_one

BASE = 1 << 15


def split(a: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Use signed digits of the same sign as each entry."""
    require(np.max(abs(a)) <= B and B == BASE**2, "digit range")
    hi = np.sign(a) * (abs(a) // BASE)
    lo = a - hi * BASE
    return lo.astype(np.float64), hi.astype(np.float64)


def real_product(left: np.ndarray, right: np.ndarray) -> np.ndarray:
    """Every dot product of digits has absolute sum <= 2048 * 2^30."""
    require(left.shape[1] == right.shape[0] <= 2048, "inner dimension")
    a, b = split(left)
    c, d = split(right)

    def integer(z: np.ndarray) -> np.ndarray:
        require(np.max(abs(z)) <= 2**41 and np.all(z == np.rint(z)), "digit dot")
        return z.astype(np.int64)

    high = integer(b @ d)
    middle = integer(a @ d) + integer(b @ c)
    return (high * BASE + middle) * BASE + integer(a @ c)


def comparison(products: list) -> Callable[[Pair, Pair], Pair]:
    def checked(left: Pair, right: Pair) -> Pair:
        re, im = multiply(left, right)
        a, b = left
        c, d = right
        require(np.array_equal(re, real_product(a, c) - real_product(b, d)), "real")
        require(np.array_equal(im, real_product(a, d) + real_product(b, c)), "imag")
        products.append({"n": len(re), "sha256": digest(re, im)})
        return re, im

    return checked


def run() -> None:
    """Run the ordinary verifiers, cross-checking products before any reduction."""
    folder = Path(__file__).resolve().parent
    reports = {}
    for name, verify, source in (
        ("one", lambda: certify_one.run(receipt=True), folder.parent / "kappa_one"),
        ("three", certify_three.run, folder),
    ):
        products = []

        result = io.StringIO()
        with (
            patch.object(certify_one, "multiply", comparison(products)),
            redirect_stdout(result),
        ):
            verify()
        require([p["n"] for p in products] == [1024] * 3 + [2048] * 3, "product count")
        stored = json.loads((source / "witnesses.json").read_text())
        reports[name] = {
            "same_receipt": json.loads(result.getvalue()) == stored,
            "products": products,
        }
    print(json.dumps(reports, indent=2, sort_keys=True))


if __name__ == "__main__":
    run()
