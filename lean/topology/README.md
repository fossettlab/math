# Checking the continuous lower bound with Borsuk–Ulam

Run `bash lean/topology/verify.sh` from the repository root. It builds
[SphereAntipodes](../companions/SphereAntipodes.lean) and the finite cut
theorem using the main Lean toolchain. It then checks the three endpoint
declarations in [Unconditional](Unconditional.lean) and audits their axioms.

## Historical build only

The original dependency was unavailable on the last CI run. The optional
one-argument mode adapts the sphere theorem import for an archived checkout.

The [HamSandwich project](https://github.com/akopjan/HamSandwich/tree/76202dbbb6610ffcebbccfbf7a56f833a4c2a376) proves the real sphere theorem in Lean 4.28.0. Its [Borsuk–Ulam module](https://github.com/akopjan/HamSandwich/blob/76202dbbb6610ffcebbccfbf7a56f833a4c2a376/HamSandwich/SphereOddDegree/BorsukUlam.lean) is an external dependency under the Apache 2.0 license.

From the root of this repository with elan, Git and Python 3 installed, run

```sh
work=$(mktemp -d)
git clone https://github.com/akopjan/HamSandwich.git "$work/HamSandwich"
git -C "$work/HamSandwich" checkout --detach 76202dbbb6610ffcebbccfbf7a56f833a4c2a376
(cd "$work/HamSandwich" && lake exe cache get)
bash lean/topology/verify.sh "$work/HamSandwich"
```

The script compiles the finite proof from source in the dependency’s Lean environment. It changes the spelling of orthogonalProjectionOnto to orthogonalProjection in temporary copies for Mathlib 4.28. The main build separately checks the definition of singular values against Mathlib 4.31.

For a complex input subspace of dimension k and a smaller complex state of dimension m, the real sphere has dimension 2k−1. The real state dimension 2m fits inside 2k−1. [Antipodes](../streaming-sar/Antipodes.lean) pads the state with zeros, applies the real sphere theorem and recovers equality of the original states. [Unconditional](Unconditional.lean) supplies the real theorem from the pinned dependency.

The resulting claim concerns a continuous encoder and arbitrary decoder for a finite linear cut with uniform error. The spectral asymptotics and numerical radar enclosures have separate arguments.
