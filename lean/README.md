# Proofs by study

Run the following commands from this directory with the pinned Lean toolchain.
Each row gives a focused build. Use the complete build to audit every declaration.

| Study | Entry point | Focused build |
| --- | --- | --- |
| [Streaming SAR](streaming-sar/README.md) | [Finite cut](streaming-sar/FiniteTheorem.lean) and [continuous bound](topology/Unconditional.lean) | `lake build StreamingSAR && bash topology/verify.sh` |
| [Chirp memory](companions/README.md#the-three-limits) | [Quadratic taps](companions/SectionFourRealization.lean), [vanishing schedules](companions/SectionFive.lean), [later transitions](companions/SectionSix.lean) | `lake build SectionFourRealization SectionFive SectionSix` |
| [Hankel dilations](companions/README.md#dilated-filters) | [Minima](companions/Minima.lean), [periodic realization](companions/Periodic.lean), [threshold](companions/Threshold.lean) | `lake build Minima Periodic Threshold Four Stationary Direct` |

The companion sources share a module search path. The [sphere proof](companions/SphereAntipodes.lean)
also serves the streaming study. The prime cyclic sphere hypothesis for the nonlinear
dilation result is separate.

```bash
set -eo pipefail
lake exe cache get
lake build 2>&1 | tee build-report
python3 ../examples/check_proofs.py build-report
bash topology/verify.sh
```

[Declaration catalogue](formalization.yaml) · [Proof dependencies and scope](companions/README.md)
