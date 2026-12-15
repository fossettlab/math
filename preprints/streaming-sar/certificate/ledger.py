"""Verify arithmetic margins, evidence identifiers and the final brackets."""

import json
import sys
from fractions import Fraction as F
from certify import ROOT, digest

if not __debug__:
    sys.exit("Assertions required")
u = F(1, 2**53)


def gamma(n: int) -> F:
    return n * u / (1 - n * u)


eps = F("3e-13")
assert 2 * gamma(2 * 320 + 4) < eps
assert 2 * gamma(2 * 256 + 81 + 4) < eps
assert 2 * gamma(2 * 66048 + 4) < F("4e-11")
assert 40 * (F("1.5e-11") + 640 * eps) < F("1e-6")
assert F("1.000001") * eps < F("4e-13")
entry = 320 * (F("1.5e-14") + F("4e-13") * F(".006") + eps * F("1.5") * F(".006"))
assert 10320 * entry < F("1e-7")
assert 2 * 256 * 10320 * 32768**2 < 2**63
defect = 10240 * F("2e-9") + eps * 2 * 1000**2
assert F(".085") - defect > F(".291") ** 2
assert F(".291") - F("1e-7") > F("1.000001") * F(".29")
# Cosine summation and the positive semidefinite slack test.
err = 258 * 161 * (F("2.1e-14") + F("1e-15") * F(".006") + eps * 2 * F(".006"))
assert err < F(".00001")
gram = 256 * (F("1.5e-9") + eps * (258 * 2 + 256 * 72) + F("1e-12"))
assert F("5.75") ** 2 + gram < F("5.7501") ** 2
assert F("5.751") / (1 - (F(22, 7) * 160 / 4096) ** 2 / 2) < F("5.80")
assert (F("5.725") - F("0.001")) ** 2 > F("5.72") ** 2 * F("1.00002")
# The upper limit on the threshold count uses the projected energy.
gerr = 66048 * (2 * F("1e-14") * F(".006") + F("4e-11") * F(".006") ** 2)
assert gerr < F("2e-10")
assert 320 * (gerr + gamma(320) * 3) < F("1e-7")
assert 320 * F("1e-7") * F("1.000001") + 2 * 320 * eps * F(
    "1.5"
) * 425 * 1600 + 320 * eps * F("1.5") * 150000 < F(".001")
assert F("40620.5") - 28 * F(".001") - F(".001") > 40620 * F("1.000001")
receipt = json.loads((ROOT / "receipt.json").read_text())
assert receipt["shift"] == "0.085" and receipt["max_component"] < 1e-9
for name, h in receipt["files"].items():
    assert digest(ROOT / name) == h
gain = json.loads((ROOT / "gain.json").read_text())
assert gain["source"] == digest(ROOT / "gain.py") and gain["upper"] == "5.80"
ceiling = json.loads((ROOT / "ceiling.json").read_text())
assert ceiling["captured"] > 40620.5
limit = 28 * 256 + int(F(340) / F("0.286") ** 2)
assert ceiling["cut_ceiling"] == limit
n = 10240 - receipt["negative"]
assert n == receipt["positive"]
for width in (192, 224, 256):
    lo = n - 40 * (256 - width)
    print(width, lo, 80 * width, round(80 * width / lo, 4))
print("Single cut ceiling", limit, "improvement", n / 870)
