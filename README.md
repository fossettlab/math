# Fossett Lab mathematics

We study mathematical questions that arise in collecting and interpreting geospatial data. The [catalogue](CONTENTS.md) lists the preprints, their sources and the checks available for each result.

[Study history](HISTORY.md) · [Lean by study](lean/README.md) · [Manuscript templates](templates/README.md)

| Study | Question | Reproduce |
| --- | --- | --- |
| [Streaming SAR](preprints/streaming-sar/paper.pdf) | How much of an echo must a radar processor retain? | [Methods](preprints/streaming-sar/METHODS.md) |
| [Chirp memory](preprints/chirp-memory/paper.pdf) | How does tighter error tolerance change memory requirements? | [Methods](preprints/chirp-memory/METHODS.md) |
| [Dilated filters](preprints/hankel-dilations/paper.pdf) | How much memory can a clock save? | [Methods](preprints/hankel-dilations/METHODS.md) |
| [Chirp crossover](preprints/chirp-crossover/paper.pdf) | When do later transitions disappear? | [Methods](preprints/chirp-crossover/METHODS.md) |

## How much does a radar have to remember?

A radar echo can contribute to many successive image lines. If the processor can read each echo only once, how much information must it retain? [Minimum Streaming State for Sampled Oscillatory Filters](preprints/streaming-sar/paper.pdf) bounds that amount by counting the independent ways past inputs can affect later outputs.

The paper is a research preprint awaiting independent human review. The main theorem has a written proof. [Lean](lean/streaming-sar/) checks the finite cut lower bound and projected recurrence. The [companion proof of Borsuk–Ulam](lean/companions/SphereAntipodes.lean) now supplies the antipodal result in the main build. The older [separate topology build](lean/topology/) uses an external dependency whose pinned revision was unavailable at the last check. The numerical bounds concern one specified filter. The spotlight experiments measure a separate imaging algorithm on CPUs.

[Run a pulse through both processors](examples/README.md) to compare memory and error. The [proof map](lean/streaming-sar/README.md) explains how to build the Lean project and which parts of the paper it checks.

## Two questions about causal memory

[**Causal memory of sharply truncated chirps**](preprints/chirp-memory/paper.pdf) asks how much of a delay line can be saved as the error tolerance shrinks. For a chirp sweeping half the frequency band, the required fraction rises from one quarter at error $H^{-1/3}$ to seven eighths at $1/(4\sqrt H)$ in the large-lag limit. An [integer calculation](preprints/chirp-memory/METHODS.md) gives separate bounds at lag 1,024.

[**Causal memory of dilated filters and the cost of linear time invariance**](preprints/hankel-dilations/paper.pdf) asks when a clock helps. At tolerance 13, one filter needs 101 complex coordinates with a time-invariant linear update and just 26 with a periodic update. A second filter with exactly the same Hankel singular values needs none. The [general theorem](preprints/hankel-dilations/dilation.tex) identifies the error threshold for dispensing with state altogether.

These companion preprints have written proofs and await independent human review. [Lean proves Theorem 1 for quadratic chirps](lean/companions/README.md#the-three-limits) from the sampled taps. The strict singular-value count, the least memory with continuous prefix encoders and the least stationary linear memory all have the same limiting fraction at every transition and between transitions for fixed power laws. For [arbitrary vanishing tolerances](lean/companions/README.md#arbitrary-tolerances-in-section-5), all three follow the same series in equation (6), even when the fractions oscillate. [Equation (7)](lean/companions/README.md#later-transitions-in-section-6) gives a common triangular shape for later transitions. For the sampled quadratic chirp the horizon tends to infinity before the order of the transition. The [finite integer certificate](preprints/chirp-memory/METHODS.md) has a separate verifier. For [dilated filters](lean/companions/README.md#dilated-filters), Lean checks the zero-state threshold, the stationary lower bound and the 26-slot processor. The general nonlinear dilation proof still assumes the prime cyclic sphere theorem. Both companions study mathematical filters and make no new radar measurements.

## When does a chirp transition disappear?

[The finite-ratio crossover for a sampled chirp](preprints/chirp-crossover/paper.pdf) studies what happens when the recording length and transition order grow together. A small change in tolerance exposes fewer modes as the recording gets shorter relative to the order. The paper gives the limiting curve and the threshold at which its peak disappears. It concerns singular values and gives no processor construction.

The written proof awaits independent human review. The [reproduction guide](preprints/chirp-crossover/METHODS.md) covers the finite checks and their limits. The crossover theorems have no Lean verification.

## Tool and computational resource disclosure

Claude Fable 5.2 reviewed the crossover proof.

OpenAI Codex contributed to the arguments, text, software and computational checks. Claude Fable 5.2 contributed ideas and adversarial reviews for the companion papers. The methods for [streaming radar](preprints/streaming-sar/METHODS.md), [chirps](preprints/chirp-memory/METHODS.md) and [dilated filters](preprints/hankel-dilations/METHODS.md) describe the computational environments, checks and limitations. Total costs and energy use are unknown.

## License

The original software in this repository, including the Lean proofs, numerical verification code, examples and build scripts, is licensed under the [Apache License, Version 2.0](LICENSE).

The license does not cover the manuscripts, their LaTeX source, figures, accompanying prose or numerical data. All rights in those materials are reserved by their respective rights holders. Third-party dependencies and external datasets retain their own terms.
