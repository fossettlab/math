# Manuscript catalogue

## Signal processing

All four preprints await independent human review. The [proof index](lean/README.md)
lists the build targets. The streaming results have finite Lean bounds.
The chirp memory proof starts from the original quadratic taps. The nonlinear
dilation lower bound uses a prime cyclic sphere hypothesis in Lean.

### Minimum Streaming State for Sampled Oscillatory Filters

Fossett Laboratory

- [Preprint](preprints/streaming-sar/paper.pdf) and [LaTeX source](preprints/streaming-sar/paper.tex)
- [Spectral estimates](preprints/streaming-sar/spectral.tex) and [examples](preprints/streaming-sar/applications.tex)
- [Radar calculations](preprints/streaming-sar/radar.tex) and [finite certificate](preprints/streaming-sar/certificate/)
- [GOTCHA](preprints/streaming-sar/native/) and [Sandia RVR](preprints/streaming-sar/flight2/) experiments
- [Build and replication instructions](preprints/streaming-sar/METHODS.md)
- [Lean proofs and scope](lean/streaming-sar/README.md)
- [Relation to earlier work](preprints/streaming-sar/RELATED.md) and [BibTeX citation](preprints/streaming-sar/citation.bib)

### Causal memory of sharply truncated chirps

Fossett Laboratory

- [Preprint](preprints/chirp-memory/paper.pdf) and [LaTeX source](preprints/chirp-memory/paper.tex)
- [Smooth sweeps](preprints/chirp-memory/smooth.tex), [path reduction](preprints/chirp-memory/reduction.tex) and [causal realization](preprints/chirp-memory/causality.tex)
- Lean proofs of the [quadratic chirp theorem](lean/companions/README.md#the-three-limits), [equation (6) for arbitrary vanishing tolerances](lean/companions/README.md#arbitrary-tolerances-in-section-5) and [equation (7) for later transitions](lean/companions/README.md#later-transitions-in-section-6)
- [Finite comparison](preprints/chirp-memory/certificate.tex), [integer verifier](preprints/chirp-memory/hierarchy/audit/verify.py) and [short replay](preprints/chirp-memory/hierarchy/audit/replay.py)
- [Build and replication instructions](preprints/chirp-memory/METHODS.md)
- [Relation to earlier work](preprints/chirp-memory/RELATED.md) and [BibTeX citation](preprints/chirp-memory/citation.bib)

### Causal memory of dilated filters and the cost of linear time invariance

Fossett Laboratory

- [Preprint](preprints/hankel-dilations/paper.pdf) and [LaTeX source](preprints/hankel-dilations/paper.tex)
- [Periodic and stationary minima](preprints/hankel-dilations/bounds.tex), [dilation theorem](preprints/hankel-dilations/dilation.tex) and [bounds near the threshold](preprints/hankel-dilations/threshold.tex)
- [Lean checks of the dilation theorem and finite example](lean/companions/README.md#dilated-filters)
- [Periodic schedules](preprints/hankel-dilations/check_periodic.py) and [exact table calculations](preprints/hankel-dilations/check.py)
- [Build and replication instructions](preprints/hankel-dilations/METHODS.md)
- [Relation to earlier work](preprints/hankel-dilations/RELATED.md) and [BibTeX citation](preprints/hankel-dilations/citation.bib)

### The finite-ratio crossover for a sampled chirp

Fossett Laboratory

- [Preprint](preprints/chirp-crossover/paper.pdf) and [LaTeX source](preprints/chirp-crossover/paper.tex)
- [Operator proof](preprints/chirp-crossover/proof-details.tex), [sampled comparison](preprints/chirp-crossover/sampled-comparison.tex) and [uniform estimates](preprints/chirp-crossover/uniform-estimates.tex)
- [Reproduction and verification scope](preprints/chirp-crossover/METHODS.md) and [BibTeX](preprints/chirp-crossover/citation.bib)
