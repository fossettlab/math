# Reproducing the finite-ratio chirp crossover

[Paper](paper.pdf) · [Source](paper.tex) · [Citation](citation.bib) · [Checksums](SHA256SUMS)

Theorem 1 concerns a reduced matrix. Theorem 2 counts small singular values of a sampled quadratic chirp when $H/(j^3\log j)$ tends to a fixed positive number. The result concerns the count on bounded logarithmic threshold intervals. It gives no finite onset guarantee or processor construction. Both proofs await independent human review. Neither theorem has been checked in Lean.

## Build and reproduce

Run in this directory with Python 3.12, a TeX installation with latexmk and pdfLaTeX, and shasum. Use a fresh virtual environment outside this directory. Keep assertions enabled.

~~~sh
make verify
python3 -m pip install -r requirements.txt
make paper
make reproduce
~~~

The PDF build uses the supplied table and plot. The reproduction target writes regenerated inputs into build/ and compares the table exactly. PDF metadata may vary by renderer. To run only Appendix Q use python3 check_sampled_comparison.py. The tests use synthetic matrices and require no external data.

## Evidence and limits

- Section 18 uses [graph projections](check_crossover.py) and [profile diagnostics](check_profile.py) at $D=24,48,72$. Ball arithmetic builds the graph corner. Eigenvalues, quadrature and reported errors use floating point. [Table generation](table.py) reads [the archived output](finite.txt). [Figure generation](figure.py) plots formulas.
- [Order](check_order.py) tests finite moves. [Trace](check_trace.py) compares finite products with direct projection. Finite truncation removes one of the shift partners at the edge.
- [Appendix Q](check_sampled_comparison.py) checks 20 counts by two routes sharing the same pole enclosures. Removing the early projection changes two counts. The finer scan selects discrepancies with the ideal matrix. These checks depend on the code and arithmetic libraries. They do not establish convergence.
- [The Marchenko calculation](MARCHENKO.md) gives the finite matrix identity used for comparison with prior work.

## Appendix Q bounds

Write $\tau=\sqrt H\,v_j$. For the winding calculation use an angular step $h=2\pi/M$ and expand the first $M$ terms through degree eight in the fractional step. Since $\sum n^9r^n\le9!/(1-r)^{10}$, the uniform error is bounded by $h^9/(1-r)^{10}+r^M/(1-r)$. The code subdivides arcs until the Taylor variation and remainder separate each arc from zero.

For finite columns $V$ with Gram $G$ and diagonal residue matrix $A$, take the Hermitian block matrix with diagonal blocks $G,\bar G$ and lower left block $t A^{-1}$. Its positive inertia minus the number of columns counts singular values of $VAV^t$ above $t$. Indeed congruence by the inverse square roots of the diagonal blocks leaves identity blocks and an off-diagonal block with singular values $t/\sigma_i(VAV^t)$ on the nonzero spectrum. The strict tests exclude ties.

With $P(z)=\sqrt H\,a(z)$ and the contour radius $r$ of Appendix G,
use $N_0=\lfloor 8Dj/9\rfloor$. The [contour algorithm](check_sparse_balls.py)
uses only the coefficient modulus bound. It proves the winding equals
$N_0$ in these cases and provides $b_0\le\min_{|z|=r}|P(z)|$.
Newton iterates propose centers $w$. For $\epsilon_0=2^{-128}$ check
$$
 |P(w)|+H^3\epsilon_0^2<|P'(w)|\epsilon_0 .
$$
The disks are inside the contour and strictly radially ordered.
The bound $\sup_{|z|\le1}|P''(z)|\le H^3$ gives one simple zero per
disk and bounds the derivative change. Equality with the winding
exhausts the interior. No unlabeled rank allowance enters this test.

1. **All residues, finite columns.** The outer norm is bounded by
   $\delta_0=\tau r^{1-H}/b_0$ by Fourier multiplication and diagonal
   weighting. Use the unnormalized finite Gram
   $(1-(\bar z_i z_k)^H)/(1-\bar z_i z_k)$ and inverse residue
   coefficients $P'(z_i)z_i^H/\tau$ in the Schur complement of
   the inertia test described above. Test at $b\pm\delta_0$ for
   $b=e^{-s}$. The program requires equal strict inertia counts.
2. **Ordered projected block.** Use the normalized infinite columns
   and $a_i=\tau z_i^{-H}/(P'(z_i)(1-|z_i|^2))$. Let $F=E\cup J$.
   Define
   $$
   c_i=\prod_{k\in F,\ k\ne i}|B_k(z_i)|^{-2},\quad
   \eta^2=\left(\sum_{i\in F}c_i\right)
          \left(\sum_{i\in F}|z_i|^{2H}\right),\quad
   \epsilon=\sum_{i\in E}c_i/|a_i|,\quad
   \delta=\delta_0+\sum_{i\notin F}|a_i|.
   $$
   Here $c_i$ is the diagonal of the inverse Gram on $F$, hence
   the squared row norm of $R^{-1}$. The two sums in $\eta^2$
   bound the loss of the orthonormal columns by Frobenius norms.
   The early error is a sum of rank-one inverse errors, bounded by
   $\epsilon$. The largest late and early errors in these examples
   were below 0.00419 and 0.000165 respectively.

For positive denominators and $b>\delta$, take
$$
 b_{\rm hi}=\frac1{(1-\eta^2)/(b+\delta)-\epsilon},\qquad
 b_{\rm lo}=\frac1{1/(b-\delta)+\epsilon}.
$$
The lower bound on the count uses $|E|$ plus the count above
$b_{\rm hi}$ in $M_J$. Indeed a reciprocal no larger than
$(1-\eta^2)/(b+\delta)-\epsilon$ remains at most
$(1-\eta^2)/(b+\delta)$ after the inverse perturbation. Inverting,
restricting and charging $\delta$ leaves a singular value at
least $b$. Reversing the inequalities gives the upper bound
using $b_{\rm lo}$. The code checks positivity and computes both
inertias from the Hermitian dilation of the ordered block (22).
In both routes NumPy only suggests a change of basis. Strict
absolute diagonal dominance after ball congruence proves
nonsingularity and fixes the signs by shrinking the off-diagonal
entries continuously to zero. It also implies the proposed
square change of basis is invertible.

## Tool and computational resource disclosure

OpenAI Codex contributed mathematical arguments, implementation, tests and writing. Claude Fable 5.2 provided adversarial proof reviews. The checks used Python 3.12, NumPy 2.3.5, python-flint 0.9.0 and ReportLab 4.4.10. The sampled test uses 192-bit ball arithmetic. The distributed PDF was built with Tectonic in cached mode. Total compute cost and energy use are unknown.
