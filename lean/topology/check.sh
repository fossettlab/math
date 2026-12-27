#!/usr/bin/env bash
# Run inside the Lean 4.28 environment of the pinned HamSandwich checkout.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
cp "$here"/../streaming-sar/*.lean "$here/Unconditional.lean" "$tmp/"
# Adapt only the provider of the sphere theorem for the historical build.
sed -e 's/^import SphereAntipodes$/import HamSandwich.SphereOddDegree.BorsukUlam/' \
    -e 's/Chirp.Sphere.real_antipodes/by intro n f; exact SphereOddDegree.borsuk_ulam f/' \
    "$here/Unconditional.lean" > "$tmp/Unconditional.lean"
export LEAN_PATH="$tmp:${LEAN_PATH:-}"
cd "$tmp"
for module in Energy Windows FiniteBound Realization Coordinates SpectralCut CutBounds FiniteTheorem Antipodes Unconditional; do
    # Mathlib renamed orthogonalProjection to orthogonalProjectionOnto after 4.28.
    sed 's/orthogonalProjectionOnto/orthogonalProjection/g' "$module.lean" > "$module.compat"
    mv "$module.compat" "$module.lean"
    lean -o "$module.olean" "$module.lean"
done
