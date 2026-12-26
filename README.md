# Fossett Lab mathematics

We study mathematical questions that arise in collecting and interpreting geospatial data. The [catalogue](CONTENTS.md) lists the preprints, their sources and the checks available for each result.

## How much does a radar have to remember?

A radar echo can contribute to many successive image lines. If the processor can read each echo only once, how much information must it retain? [Minimum Streaming State for Sampled Oscillatory Filters](preprints/streaming-sar/paper.pdf) bounds that amount by counting the independent ways past inputs can affect later outputs.

The paper is a research preprint awaiting independent human review. The main theorem has a written proof. [Lean](lean/streaming-sar/) checks the finite cut lower bound and projected recurrence. The separate [topology build](lean/topology/) requires an external Borsuk–Ulam proof. Its pinned upstream revision was unavailable at the latest check. The numerical bounds concern one specified filter. The spotlight experiments measure a separate imaging algorithm on CPUs.

[Run a pulse through both processors](examples/README.md) to compare memory and error. The [proof map](lean/streaming-sar/README.md) explains how to build the Lean project and which parts of the paper it checks.

## Two questions about causal memory

[**Causal memory of sharply truncated chirps**](preprints/chirp-memory/paper.pdf) asks how much of a delay line can be saved as the error tolerance shrinks. For a chirp sweeping half the frequency band, the required fraction rises from one quarter at error $H^{-1/3}$ to seven eighths at $1/(4\sqrt H)$ in the large-lag limit. An [integer calculation](preprints/chirp-memory/METHODS.md) gives separate bounds at lag 1,024.

[**Causal memory of dilated filters and the cost of linear time invariance**](preprints/hankel-dilations/paper.pdf) asks when a clock helps. At tolerance 13, one filter needs 101 complex coordinates with a time-invariant linear update and just 26 with a periodic update. A second filter with exactly the same Hankel singular values needs none. The [general theorem](preprints/hankel-dilations/dilation.tex) identifies the error threshold for dispensing with state altogether.

These companion preprints have written proofs and await independent human review. The chirp paper also has a computer-assisted finite result. The [companion Lean proofs](lean/companions/README.md) check the zero-state threshold, the stationary lower bound, the 26-slot processor and the chirp path calculation. The general nonlinear dilation proof in Lean takes the prime cyclic sphere theorem as a hypothesis. For the quadratic chirp, [Lean proves the asymptotic singular-value count](lean/companions/README.md#singular-value-count-in-section-4) from the original taps at every critical power and between transitions. Lean also checks the [smooth correction](lean/companions/README.md#smooth-correction-in-section-4), its full sequence gain and the rank cost of approximating the corrected cut. The conclusions for the two processor minima still rely on the written proof. Both companions study mathematical filters and make no new radar measurements.

## Tool and computational resource disclosure

OpenAI Codex contributed to the arguments, text, software and computational checks. Claude Fable 5.2 contributed ideas and adversarial reviews for the companion papers. The methods for [streaming radar](preprints/streaming-sar/METHODS.md), [chirps](preprints/chirp-memory/METHODS.md) and [dilated filters](preprints/hankel-dilations/METHODS.md) describe the computational environments, checks and limitations. Total costs and energy use are unknown.

## License

The original software in this repository, including the Lean proofs, numerical verification code, examples and build scripts, is licensed under the [Apache License, Version 2.0](LICENSE).

The license does not cover the manuscripts, their LaTeX source, figures, accompanying prose or numerical data. All rights in those materials are reserved by their respective rights holders. Third-party dependencies and external datasets retain their own terms.
