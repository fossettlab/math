# Finite Gram calculation

## A finite Marchenko Hankel operator with exactly the same singular values

Use the matrix $K$ of [Section 1](paper.pdf) on any finite consecutive
interval $J$, with $D,d>0$ and center $\nu$. Write
$$
 x_n=(n-\nu)/D,\quad \gamma=d/(2\pi D),\quad
 \beta=d/\pi=2D\gamma,\quad z_n=x_n+i\gamma,
 \qquad A_n=e^{-(d-1)x_n-i\pi D x_n^2}.
$$
Let $\ell_n=n-\min J$, $r_n^{\rm right}=\max J-n$ and
$$
 b_\ell=\prod_{m=1}^{\ell}(1-i\beta/m),\quad b_0=1,\qquad
 R_n=-2i\gamma\,\overline{A_n}\,\overline{b_{\ell_n}}^{\,2}.
$$
Consider the finite-rank linear operator on $L^2(0,\infty)$
$$
 (\mathcal F f)(y)=\int_0^\infty\Omega(y+t) f(t)\,dt,\qquad
 \Omega(t)=\sum_{n\in J}R_n e^{i z_n t}.
$$
Its nonzero singular values, with multiplicity, are **exactly**
those of $K$. No large-$D$ replacement or rank error occurs here.

**Proof.** Let $V e_n(t)=e^{i z_n t}$. Its Gram matrix and a
normalized transpose are
$$
 G_{mn}=\frac{i}{z_n-\bar z_m},\qquad
 H_{mn}=2\gamma\bar G_{mn}=\frac{\beta}{\beta+i(n-m)}.
$$
Put $E=\operatorname{diag}(b_{\ell_n})$. We have $U^*U=E^*HE$.
Indeed let $p_j=(-i\beta)_j/j!$ be the Taylor coefficients of
$(1-z)^{i\beta}$. Number the rows from zero temporarily. The entry
at $(m,n)$ of $U^*U$ is
$\sum_{k=0}^{\min(m,n)}\bar p_{m-k}p_{n-k}$.
For positive $m,n$,
$$
 \bar b_m b_n-\bar b_{m-1}b_{n-1}
  =\bar p_m p_n\big(1+i(n-m)/\beta\big).
$$
Multiplication by $H_{mn}$ gives the same diagonal difference.
The first row follows from $H_{0n}b_n=p_n$ and the first column
by conjugation. This proves the identity.

Consequently $\sqrt{2\gamma}\,V\bar E$ and $\bar U$ have the same
positive definite Gram matrix. There is an isometry $Q$ from the
label space into $L^2(0,\infty)$ with
$V=Q\bar U\bar E^{-1}/\sqrt{2\gamma}$. Transpose is with respect
to ordinary coordinate conjugation on the two spaces. Hence
$$
 \mathcal F=V\operatorname{diag}(R_n)V^t=-i Q\bar K Q^t .
$$
Since $Q^t\bar Q=I$, this proves the assertion. In particular, with
$R=\operatorname{diag}(R_n)$, cyclic permutation gives
$$
 \det(I+e^{2s}K^*K)
 =\det(I+e^{2s}G R\bar G\bar R).
$$
Conjugating just $G$ on the right without also conjugating $R$
can change this determinant.

## Tool and computational resource disclosure

OpenAI Codex assisted the algebraic derivation. This identity uses no numerical data. See [Methods](METHODS.md) for the scope of review.
