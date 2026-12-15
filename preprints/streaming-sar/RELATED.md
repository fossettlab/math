# What the geometric state law adds

A cut separates the recordings already read from the image lines still due. Theorem 1 relates the largest occupied position–frequency volume across cuts to the state needed to approximate the whole output stream. Its scope depends on separation of one phase map, a density floor on the other image, regularity near the cutoff and the allowed range of tolerances. The following comparisons identify where a direct substitution into an earlier theorem would need additional arguments. Priority remains open.

## Realization and error

Exact linear state dimension from past-to-future ranks is classical. Approximation of those blocks alone leaves a question about error accumulated across successive outputs. [Sandberg and Rantzer, Theorems 1 and 2](https://lucris.lub.lu.se/ws/portalfiles/portal/4812893/625601.pdf) address induced error for balanced time-varying systems. The general bound depends on how discarded singular values vary over time. A pointwise cap alone does not control their max–min ratios. For example, values alternating between a cap and an arbitrarily small positive fraction of it satisfy the cap. This observation concerns the bound and makes no assertion that such variation occurs in a particular radar.

For a stationary finite impulse response filter, classical balanced truncation already offers a route from sufficiently small singular values to an induced-error approximation. With at most a constant times H^d discarded values each below H^(-p), twice their sum is negligible relative to H^(-κ) for p greater than d + κ. The geometric part of the problem is to show that so few directions exceed that small threshold after modifying the lag boundary within budget.

## Concentration and sampling

[Franceschetti](https://arxiv.org/abs/1405.1761) connects geometric concentration counts to communication limits. [Marceca, Romero and Speckbacher](https://arxiv.org/pdf/2301.11685) bound transition counts for Fourier concentration with separate spatial and frequency restrictions. Even when a quadratic phase reduces to a Fourier kernel by multiplying rows and columns by phases, the cutoff here couples the two indices. For example, the pairs (0, M−1) and (M−1, 0) are allowed but (M−1, M−1) is excluded for M greater than one. No Cartesian product of row and column sets has that property.

[Cordero, Nicola and Rodino](https://arxiv.org/abs/0710.3652) describe localization near the canonical transformation. [Stefanov](https://arxiv.org/abs/1811.01240) treats sampling and aliasing for Fourier integral operators. The additional estimates to check here are the lattice count for the sharp lag triangle and the polynomial-threshold count for the tapered triangle. Overlaps of the allowed phase image contribute once to volume. Uniformity over cuts is needed before taking the largest count.

## Radar

[StreamAZ](https://arxiv.org/abs/2605.10340) also produces radar images line by line. Here the operator is prescribed and the accuracy criterion covers every input of bounded energy. A measured image error on a particular flight cannot establish that uniform guarantee. Conversely the guarantee alone gives no deadline in seconds.

## Tool and computational resource disclosure

OpenAI Codex compared the cited results and the manuscript. The comparison is selective. It provides no independent human judgment of priority. Energy use and cost were unmeasured.
