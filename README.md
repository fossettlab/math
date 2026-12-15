# Fossett Lab mathematics

We study mathematical questions that arise in collecting and interpreting geospatial data. The [catalogue](CONTENTS.md) links each paper to its source, experiments and formal proofs.

## How much does a radar have to remember?

A radar echo can contribute to many successive image lines. If the processor can read each echo only once, how much information must it retain? [Minimum Streaming State for Sampled Oscillatory Filters](preprints/streaming-sar/paper.pdf) bounds that amount by counting the independent ways past inputs can affect later outputs.

The paper is a research preprint awaiting independent human review. The main theorem has a written proof. [Lean](lean/streaming-sar/) checks the finite cut lower bound and projected recurrence. The [topology build](lean/topology/) includes the Borsuk–Ulam proof used for continuous encoders. The numerical bounds concern one specified filter. The spotlight experiments measure a separate imaging algorithm on CPUs.

[Run a pulse through both processors](examples/README.md) to compare memory and error. The [proof map](lean/streaming-sar/README.md) explains how to build the Lean project and which parts of the paper it checks.

## Tool and computational resource disclosure

OpenAI Codex contributed to the arguments, text, software and computational checks. The [methods](preprints/streaming-sar/METHODS.md) describe the computational environments, checks and limitations. Energy use and cost were unmeasured.

## License

The original software in this repository, including the Lean proofs, numerical verification code, examples and build scripts, is licensed under the [Apache License, Version 2.0](LICENSE).

The license does not cover the manuscript, its LaTeX source, figures, accompanying prose or numerical data. All rights in those materials are reserved by their respective rights holders. Third-party dependencies and external datasets retain their own terms.
