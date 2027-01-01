# Formal checks for streaming state

From the repository root, with elan installed, run

```sh
cd lean
lake exe cache get
lake build
```

The toolchain and Mathlib revision are pinned. Each proof prints its axiom dependencies. The expected set is contained in propext, Classical.choice and Quot.sound.

| Paper argument | Lean file | Scope |
|---|---|---|
| Section II, one update | [Energy](Energy.lean) | Orthogonal projection inequality given the shift identity, then telescoping |
| Section II, repeated inputs | [Windows](Windows.lean) | Coordinate shift and multiplicity of a history sample |
| Section II, finite horizon | [FiniteBound](FiniteBound.lean) | Total emitted error given a local residual bound. Incompatibility of two opposite forecasts with a common approximation |
| Section II, dimension and recurrence | [Realization](Realization.lean) | Linear dimension bound on a supplied high-gain subspace with any decoder. Continuous case conditional on antipodal coincidence. Error over any horizon for the projected dynamics given shift and residual bounds |
| Section II, stored coordinates | [Coordinates](Coordinates.lean) | A recursive encoder stores one complex number per basis element of each supplied space. Its decoded forecast satisfies the finite-horizon error bound given the shift and residual estimates. |
| Section II, spectral decomposition | [SpectralCut](SpectralCut.lean) | Counts singular values strictly above the cutoff and expands output energy in the right singular basis |
| Section II, choice of subspace | [CutBounds](CutBounds.lean) | Strict gain on the active space and a projection residual bound for its image |
| Section II, finite bounds | [FiniteTheorem](FiniteTheorem.lean) | Dimension lower bounds at a cut and an explicit coordinate recurrence with squared error bounded over every finite horizon |
| Section II, real sphere reduction | [Antipodes](Antipodes.lean) | Reduces antipodal coincidence for complex inputs to the real sphere theorem |
| Section II, singular values | [Agreement](Agreement.lean) | Checks agreement with the Mathlib 4.31 definition |
| Section VII | [Imaging](Imaging.lean) | Column error inequality, scalar implications of supplied estimates and arithmetic of the state ratio |

## Reading the finite theorem

Start with [FiniteTheorem](FiniteTheorem.lean). The two lower bounds take a finite complex linear map J from histories to future outputs and a decoder that can approximate every such output from a state. The number of singular values above the tolerance is a lower bound on the dimension of that state. The linear case needs no topological premise. The continuous case takes the antipodal coincidence conclusion of Borsuk–Ulam as the explicit argument bu. The [topology build](../topology/README.md) supplies that argument using the in-tree sphere proof. Its endpoint [continuous_state_bound](../topology/Unconditional.lean) has no antipodal coincidence premise.

The upper bound uses a sequence of cut maps. At each step the code stores coordinates of the projection onto the image of the right singular space above the tolerance divided by the square root of the maximum lag. The theorem counts the coordinates and bounds the cumulative squared error for an arbitrary horizon. It assumes the exact forecast recurrence, the history energy identity and the energy lost in a shift. To apply it to a filter, the user must identify those maps and the current pulse contribution and establish those identities. The deduction from a global processor to a decoder at a cut is given in the paper.

The asymptotic estimates in Theorem 1, the numerical matrix enclosures and the floating-point implementation remain outside this formalization.
