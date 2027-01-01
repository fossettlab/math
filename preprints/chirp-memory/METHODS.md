# Checking the chirp paper

The [paper](paper.pdf) concerns synthetic complex scalar filters. Error is absolute induced $\ell^2$ gain and memory is the peak number of complex state coordinates. The limiting theorems have written proofs. Section 7 makes a separate computer-assisted assertion for one half sweep of maximum lag 1,024.

## Build and verify

Run these commands in this directory. The tested software was Python 3.12.16, NumPy 2.3.5, ReportLab 4.4.10, GNU Make and Tectonic 0.17.0 on Apple Silicon. Tectonic builds [paper.tex](paper.tex) from the supplied vector figure and table without running Python. It may fetch standard TeX packages on a first run. With a populated cache, `make TEX_FLAGS=--only-cached paper` builds offline. The PDF is written to `paper.pdf` and the log to `build/paper.log`.

    make paper
    python3 -m venv .venv
    .venv/bin/python -m pip install numpy==2.3.5 reportlab==4.4.10
    export PYTHON="$PWD/.venv/bin/python"
    export VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1
    make checks
    make verify

If using an existing installation, set `PYTHON` to its absolute interpreter path. Only the figure generator uses ReportLab. Check the computational files with `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux.

| Command | Inputs and scope |
| --- | --- |
| `make checks` | Compares closed forms at 163 first-transition and 2,160 higher-order levels, checks the 168 archived diagnostics, then replays the scalar inequalities. The replay accepts the stored basis and residual checks. |
| **`make verify`** | Recomputes both sets of Gram matrices, the residuals, the gain charge and all seven brackets from the archived integer arrays. No SVD or FFT enters this check. |
| `make exhibits` | Regenerates [Figure 1](half-sweep.pdf) and the [table rows](bounds.tex) from the formulas, [diagnostics](hierarchy/counts.csv) and [certificate](hierarchy/witnesses.json). Run `make paper` afterwards to update the article. |
| `make dense` | Regenerates numerical proposals and performs a second calculation of the large products. Results go into `build/`. |
| `make compare` | Compares the three dense outputs byte for byte with the archived run. Exact agreement depends on the numerical environment. |
| `make regenerate` | Recreates all four basis files and the proposal JSON in `build/`, checking numerical hashes. This is also platform dependent. |

## Finite verification

[The fixed inputs](hierarchy/audit/proposals.json) are 1,024 complex tail numerators and two candidate singular-value diagonals, at scale $2^{26}$. The original taps use integer square roots and rounded powers of a root of unity. The tail entries define a particular added filter. The proof permits any proposals that pass the checks.

The left and right bases for the [original](hierarchy/audit/original-left.npz) and [extended](hierarchy/audit/corrected-left.npz) cuts are stored in four files in [hierarchy/audit](hierarchy/audit/). Each contains separate real and imaginary arrays in little-endian signed 32-bit integers at scale $2^{30}$. Sizes are $1024\times1024$ and $2048\times2048$. The [verifier](hierarchy/audit/verify.py) widens them to signed 64-bit integers and checks component bounds and column norms before multiplication. Numerical hashes cover row-major little-endian signed 64-bit integers, with all real entries first and imaginary entries second. The verifier compares every field of the numerical record, excluding the three environment strings.

[The shared arithmetic](kappa_one/certify_one.py) encloses the singular values using near-isometry and residual bounds. [The certificate calculation](hierarchy/certify_three.py) charges the full gain of the extension and the conversion from a cut to a stable realization. [Section 7](certificate.tex) justifies the normalization, overflow bounds and rounding allowances. The [short replay](hierarchy/audit/replay.py) uses only standard-library Python and can also be run alone with `python3 -I -S -B hierarchy/audit/replay.py`.

At $b=1/4$ the original lower endpoint at index 999 exceeds the threshold. At $b=3/2$ the corrected upper endpoint at index 986 fits after both gain charges. The respective positive margins are $13886491/1342504960$ and $27292198950777617/264146673456906240$ in $b$ units. These inequalities bound existence in the stated model. They provide no implementation timing or storage count in bits.

## Recreating proposals

The [dense comparison](hierarchy/check_family.py) uses three sweeps and four lags from 256 to 2,048. It counts singular values above 14 levels per case. It compares midpoint quadratures on $2^{18}$ and $2^{19}$ points, and uses direct integration for quadratic sweeps. These 168 floating-point diagnostics give no proof of an asymptotic rate.

The [product check](hierarchy/check_products.py) compares signed integer products with a second calculation using signed base-32,768 digits. Its total of 62,914,560 real components includes the inverse-lag example that shares the verifier and counts the common original cut in both runs. The comparison includes all entries of both Gram matrices and each matrix-times-basis product.

SVD conventions, floating-point libraries and machine versions affect new proposals. A change in a phase of a singular vector alone can change an entire basis hash. Use `make verify` for the fixed claim. The optional dense and regeneration targets test agreement with the particular proposal run. Different proposals require their own bounds.

## Tool and computational resource disclosure

OpenAI Codex developed the arguments, text and software and ran the numerical checks. Claude Fable 5.2 suggested a scaling heuristic and reviewed the mathematics and related work. The finite claim depends on correct execution and the written arithmetic analysis. The inputs contain no measured radar data. Total cost and energy use are unknown.

[Earlier results and scope](RELATED.md) · [Catalogue](../../CONTENTS.md)
