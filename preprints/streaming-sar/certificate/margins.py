"""Exact rational comparisons and hashes for the state bracket."""

from fractions import Fraction as F
import json
import sys
from verify_gap import ROOT, digest, v, GRID, ORDERS

if not __debug__:
    sys.exit("Assertions required")
cert = json.loads((ROOT / "certificate.json").read_text())
for name, h in cert["hashes"].items():
    assert digest(ROOT / name) == h
assert GRID == cert["grid"] == 4096 and v.CAP == cert["cap"] == 0.28
assert cert["states"] == sum(ORDERS) * 64 == 9024 and sum(ORDERS) + 320 <= 462
assert max(ORDERS) <= 38
base = v.WIDE
for line in (base / "SHA256SUMS").read_text().splitlines():
    h, name = line.split()
    assert digest(base / name) == h
assert json.loads((base / "receipt.json").read_text())["positive"] == 6039
assert json.loads((base / "ceiling.json").read_text())["gain_lower"] == "5.72"
assert json.loads((base / "gain.json").read_text())["upper"] == "5.80"
u = F(1, 2**53)
g = F("3e-13")
assert 2 * 644 * u / (1 - 644 * u) < g
assert (1 + 20 * u) ** 321 - 1 < F("1e-12")
assert F(".996") + 10 * u < F(".998") ** 2
assert (F("1.5e-11") + 710 * F("1e-14") + 20 * u * 710 * 3 + F("1e-14")) / F(
    ".002"
) < F("2e-8")
assert 2 * 39 * 64 * 258 * 256**2 < 2**63
tap = 161 * (F("3e-12") * F(".006") + F("3e-14"))
dot = g * (161 * 3 * F(".006") + 39 * 710 * F("1.5"))
transfer = 258 * (tap + dot) + 7 * F("2e-8") * 512
assert transfer < F(".0001")
defect = 256 * (F("1.5e-9") + g * 2 * (258 + 256) + F("1e-12"))
assert F(".28") ** 2 + defect < F(".2801") ** 2
assert 1 - (F(".711") / 4) ** 2 / 2 > F(".984")
ratio = F(".2802") / F(".984") / F("5.72")
assert ratio < F(".0498") and 9024 * 2 < 6039 * 3
print(ratio, float(ratio), 9024 / 6039, 16 * (141 + 145 * 64 * 258))
