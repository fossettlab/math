"""Render the two analytic panels at g=1 from the stated endpoint formulas."""

from math import pi, sqrt
from pathlib import Path

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

g = 1
q = 2 * g / pi**2
s = 0.32
r = sqrt(1 - q)
t = sqrt(s**2 + q)
lo, hi = (s + t) / 2, 1 + (s - t) / 2
assert abs(lo * (lo - s) - q / 4) < 1e-14
assert abs((1 - hi) * (1 - hi + s) - q / 4) < 1e-14
assert abs(hi - lo - (1 - t)) < 1e-14

pdf = Canvas(
    str(Path(__file__).with_name("geometry.pdf")), pagesize=(460, 205), invariant=1
)
pdf.setTitle("Projection of the occupied region")
pdf.setAuthor("Fossett Laboratory")
ink, teal, muted = map(HexColor, ("#142e43", "#00695f", "#536b7b"))
wash, amber, gray = map(HexColor, ("#d8eeea", "#ad510e", "#cfdbde"))


def label(x, y, value, color=ink, face="Helvetica", size=9, align="center"):
    pdf.setFont(face, size)
    pdf.setFillColor(color)
    fn = {
        "left": pdf.drawString,
        "right": pdf.drawRightString,
        "center": pdf.drawCentredString,
    }[align]
    fn(x, y, value)


def curve(points, color=teal, width=1, fill=None, dash=None):
    path = pdf.beginPath()
    path.moveTo(*points[0])
    for pt in points[1:]:
        path.lineTo(*pt)
    pdf.setStrokeColor(color)
    pdf.setLineWidth(width)
    pdf.setDash(dash or [])
    if fill:
        pdf.setFillColor(fill)
        path.close()
    pdf.drawPath(path, stroke=1, fill=int(fill is not None))


def grid(a, width, labels):
    for j in range(5):
        y = 27 + j * 36
        x = a + j * width / 4
        curve([(a, y), (a + width, y)], gray, 0.48)
        curve([(x, 27), (x, 171)], gray, 0.48)
        if j % 2 == 0:
            label(a - 6, y - 3, f"{j / 4:g}", muted, size=8, align="right")
        label(x, 14, labels[j], muted, size=8)
    curve([(a, 171), (a, 27), (a + width, 27)], ink, 0.75)


def square(u, v):
    return 32 + 144 * u, 27 + 144 * v


def graph(x, y):
    return 347 + 100 * x, 27 + 144 * y


label(32, 190, "A   Occupied angle pairs", face="Helvetica-Bold", size=10, align="left")
label(247, 190, "B   Limiting density", face="Helvetica-Bold", size=10, align="left")
grid(32, 144, ["0", "", "0.5", "", "1"])
grid(247, 200, ["-1", "-0.5", "0", "0.5", "1"])
for x, y, name in [(104, 2, "u"), (5, 96, "v"), (347, 2, "s")]:
    label(x, y, name, face="Times-Italic", size=11)
label(222, 96, "Density", muted, size=8, align="right")

us = [(1 - r) / 2 + r * i / 500 for i in range(501)]
area = [square(u, q / (4 * u)) for u in us]
area += [square(u, 1 - q / (4 * (1 - u))) for u in reversed(us)]
curve(area, teal, 1.2, wash)
curve([square(s, 0), square(1, 1 - s)], amber, 0.7, dash=[2, 2])
curve([square(lo, lo - s), square(hi, hi - s)], amber, 2.3)
for u in (lo, hi):
    pdf.setFillColor(amber)
    pdf.circle(*square(u, u - s), 2.5, fill=1, stroke=0)
label(87, 131, "u - v = 0.32", amber, "Helvetica-Bold", 8.5)
curve([square(0.44, 0.66), square(0.59, 0.31)], amber, 0.65)
xs = [-r + 2 * r * i / 500 for i in range(501)]
curve([graph(x, 1 - sqrt(x**2 + q)) for x in xs], teal, 1.3, wash)
curve([graph(-1, 0), graph(0, 1), graph(1, 0)], muted, 1.1, dash=[4, 3])
curve([graph(s, 0), graph(s, 1 - t)], amber, 2.2)
pdf.setFillColor(amber)
pdf.circle(*graph(s, 1 - t), 2.5, fill=1, stroke=0)
label(419, 114, f"{hi - lo:.3f}", amber, "Helvetica-Bold", 9)
curve([graph(s, 1 - t), (405, 113)], amber, 0.65)
label(274, 157, "Triangle", muted, "Helvetica", 8.5)
curve([(294, 158), (323, 137)], muted, 0.65)
pdf.showPage()
pdf.save()
