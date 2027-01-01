# Checking the dilated filters

The [paper](paper.pdf) uses synthetic finite filters. The error criterion is absolute induced $\ell^2$ gain over the whole output, including the tail after the input stops. State is the peak count of retained complex coordinates after any one sample. A known clock, the coefficient tables and the direct term are free.

## Rebuild the paper

From this directory, run the following commands with GNU Make, Python 3.12 and Tectonic. The Python checks use only the standard library. Verify the computational files with `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux.

    make checks
    make exhibits
    make paper

Use `make PYTHON=/path/to/python3 checks` to choose a different interpreter. The paper builds directly from [paper.tex](paper.tex) and the supplied [table](finite.tex). The default build may fetch standard TeX packages. Use `make TEX_FLAGS=--only-cached paper` with a populated cache. The PDF is written to `paper.pdf` and the build log to `build/paper.log`. Metadata may vary between builds.

## What the checks test

1. [The integer tests](check_periodic.py) compare the cubic invariants, four leading principal minors and the squared gain of the test vector at tolerance 13. They enumerate a complete period for each of the 2,048 pairs $1\le d\le64$, $1\le J\le32$. For each pair they track every sliding window of $d$ scalar samples, including wraparound, and count missing links on each residue modulo $2d$. This tests the schedule. The operator norm bound comes from the decomposition in Section 3.
2. [The table calculation](check.py) compares the stored rows with a fresh rational calculation for $d=101$. The first tolerance is below the largest cut singular value. For the other five columns the script checks the signs of the leading minors of both shifted Gram matrices. Their first diagonal terms are $\tau^2-64$ and $\tau^2-97$, and the squared off-diagonal is 2,112. The two integer bounds agree for $J=2,\ldots,6$. The six unrestricted minima are 101, 51, 34, 26, 21 and 17. The `exhibits` target rewrites the TeX rows.
3. The same script checks the sine normalization, first correlation and telescoping bound at lengths 2 through 64, including shifts past the support. These are floating-point diagnostics. The endpoint identities use Python's default relative tolerance and $10^{-13}$ absolute tolerance. Inequalities have an absolute allowance of $10^{-13}$.

4. For $d=101,J=4$ the integer replay also compares the paper's queue with the 26 rotating slots used in [Periodic.lean](../../lean/companions/Periodic.lean). It compares the actual retained index sets, checks for premature overwrites and reads back 2,626 distinct sample indices across 10,504 input times followed by 303 zeros. The tags are exact integers. The comparison checks selection and storage. Lean proves [the scalar output identity](../../lean/companions/Periodic.lean) for arbitrary time and input.

## How the proofs fit together

The paper derives the whole family of tolerance intervals. At tolerance 13 the leading minors certify a strict inequality. Lean's local energy inequality proves the error is at most 13 for the specific schedule at $d=101$. The two conclusions are consistent and the strict one is needed for the open interval in the paper. The replay above tests whether the implementations select the same samples. See the [claim-by-claim comparison](../../lean/companions/README.md#how-the-checks-fit-together).

For the general dilation theorem, [Minima.lean](../../lean/companions/Minima.lean) uses the paper's prefix continuity, sample timing and absolute gain convention. Its full result takes the prime cyclic sphere theorem as an explicit hypothesis. The stationary bound and zero-state characterization have no topological premise. No measured data or timing comparisons are used.

## Tool and computational resource disclosure

OpenAI Codex developed the arguments, prepared the manuscript and ran these checks. Claude Fable 5.2 suggested the radius question and the cyclic symmetry argument and reviewed the mathematics and related work. Checks used Lean and Mathlib 4.31.0, Python 3.12.16 and Tectonic 0.17.0 on Apple Silicon. Total cost and energy use are unknown.

[Earlier results and scope](RELATED.md) · [Catalogue](../../CONTENTS.md)
