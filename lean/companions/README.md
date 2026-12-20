# Lean proofs for the companion preprints

The [dilation paper](../../preprints/hankel-dilations/paper.pdf) and [chirp paper](../../preprints/chirp-memory/paper.pdf) are partially formalized. To check the proofs, start at the repository root with elan and Python 3 installed.

```sh
cd lean
lake exe cache get
lake build > build-report 2>&1 && python3 ../examples/check_proofs.py build-report
```

The [catalogue](../formalization.yaml) names 39 companion declarations and 25 earlier ones. The check requires the exact list and permits only `propext`, `Classical.choice` and `Quot.sound`. An axiom check does not discharge a hypothesis in a theorem's type. See the scope below.

## Dilated filters

**Zero state.** [Direct.lean](Direct.lean) proves `Dilation.zero_iff` for all positive integer dilations, complex taps and nonnegative tolerances. The radius is specified by its two defining inequalities. A disk of radius $R$ contains the curve, and for every proposed center some point is at distance at least $R$. Given these inequalities, a scalar processor with no state exists exactly when $\tau\ge R$. The output map may depend arbitrarily on time and the current sample. The definition tests every finite input and every observation horizon containing the delayed tail. Finite Fourier sums prove the upper bound. Restricting to one residue class gives the lower bound without any topological premise.

**Growth below the radius.** [Dilation.lean](Dilation.lean) proves the induction from constant to arbitrary phase strings, projection, averaging and the finite convolution calculation. [Threshold.lean](Threshold.lean) constructs a prime grid and a finite horizon from $\tau<R$. The factor $K$ in $d\le K m$ is chosen before the dimensions and processor. The block state has dimension $m$ and the input block has dimension $d$. The hypothesis `Within` only tests complete output blocks on strings of unit input blocks. `linear_growth` proves the bound for complex-linear state transitions starting at zero and arbitrary block decoders. `continuous_growth` requires continuous constant-string boundary encoders and the explicit prime-orbit coincidence hypothesis `Cyclic`. [Stream.lean](Stream.lean) groups individual samples into blocks and transfers the gain bound, including delayed outputs. For time-dependent complex-linear updates from zero, `clocked_growth` allows arbitrary readouts. For fixed complex-linear updates, `stationary_lower` gives $m\ge d$ even with time-dependent nonlinear readouts. If $m<d$, a unit block in the kernel of the block-to-state map resets the state to zero for every phase. This supplies the common state directly.

**Minimum memory.** [Delay.lean](Delay.lean) proves existence of a smallest disk and constructs the exact $dL$-slot delay line. [Minima.lean](Minima.lean) combines the bounds in `Dilation.dilation`. At or above the radius both minima vanish. Below it a single positive integer $K$ works for every positive dilation, with $d/K\le m_{general}\le m_{linear}\le dL$ and $d\le m_{linear}$. Only the continuous nonlinear growth bound uses the external hypothesis.

[Orbit.lean](Orbit.lean) derives `Cyclic` from `SphereTheorem` by centering the orbit and checking dimension, equivariance and freeness. The latter sphere theorem is an explicit hypothesis. In the written argument a nowhere-zero map on the unit sphere would normalize to an equivariant map to a lower-dimensional sphere with free prime cyclic action, excluded by the [classical theorem stated by Singh, p. 2](https://arxiv.org/pdf/1008.1134#page=2). A zero-dimensional target is immediate.

**Stationary approximation.** [Stationary.lean](Stationary.lean) proves that any rational approximation of degree below $d$ on the unit circle with nonvanishing denominator gives a disk for the undilated curve. `degree_lower` rules out such an approximation at 13 for the two-tap example. The transfer-function reduction in this independent proof remains in prose. The direct reset proof above bypasses that step. `common_cubic` proves the determinant identities for both three-by-three Gram matrices. Extending the spectra to the full cuts still uses the paper's tensor argument.

**Delay 101 at tolerance 13.** [Four.lean](Four.lean) derives the four-state obstruction from the five observed output blocks, including the last tail block. `linear_processor` proves that linear block updates meeting the observed gain inequality require at least 26 complex state coordinates. `continuous_lower` takes the real antipodal theorem as a hypothesis. [Periodic.lean](Periodic.lean) implements the sample-by-sample recurrence with 26 complex slots and a prescribed clock. `processor` bounds the sum of squared errors over any finite set of output times by 169 times the input energy. `paper_output` identifies every output with the paper’s formula for inputs zero before startup. The mask repeats after 808 steps. The rotating slot addresses repeat after 10,504 steps. A sample is read before its slot is overwritten. The proof assigns a nonnegative energy credit to each phase of a chain and sums the resulting local inequalities. `zero_processor` checks the other filter's error with no state. These checks specialize to the stated example. The general interval results, the near-threshold estimates and the extension to multiple channels still require the written proofs.

**Topology.** The [earlier topology build](../topology/README.md) uses a separate Lean version and an external dependency. The pinned repository returned HTTP 404 during the companion build. The continuous 26-coordinate lower bound still assumes `Forecast.RealAntipodes`. Even with that dependency the general prime cyclic theorem would still need its own proof.

## Chirp paths

[Chirp.lean](Chirp.lean) proves the two-sided inverse formula for $dI+gS$ when $S^{n+1}=0$ and $d\ne0$. For a fixed path of length $n+1$, `inverse_limit` assumes $\|S^n\|=1$, $d_H\to0$, eventual nonzero $d_H$, $d_H/\varepsilon_H\to D$ and $g_H\to G\ne0$. It proves that the reciprocal inverse norm divided by $|\varepsilon_H|^{n+1}$ tends to $|D|^{n+1}/|G|^n$. `residual` checks the signed first-row term in equation (4), and `cancellation` proves that the leading correction in (5) cancels it in the scaled limit.

This verifies the finite path calculation. It leaves the identification with the singular values of the compressed operator, the decomposition and exterior couplings in Appendix A, counting, causal realization and the final asymptotic law to the manuscript. The [integer certificate](../../preprints/chirp-memory/METHODS.md) has its own computational verifier and is outside the Lean proof.

## How the checks fit together

Keep the written proof as the reference for the model, quantifiers and interpretation. Use Lean to check the general deductions and inspect the hypotheses of each declaration. Use exact computations to reproduce finite claims and catch implementation mistakes. Floating-point experiments can diagnose discrepancies, but cannot certify a strict inequality near equality.

For the [periodic processor](../../preprints/hankel-dilations/METHODS.md), compare the sample emitted at each time with the ordered queue, including startup, wraparound and the delayed tail. The replay covers a full address period. Lean proves the output identity at every time. For the chirp, keep the finite integer certificate separate from the fixed-path limit. Neither establishes the entire asymptotic law alone. If results disagree, check the horizon, units, threshold convention and processor class before changing a claim.

## Tool and computational resource disclosure

OpenAI Codex wrote and tested these modules using Lean and Mathlib 4.31.0 on Apple Silicon. The proofs use the project’s pinned dependencies. Cost and energy are unknown. Human review remains pending.
