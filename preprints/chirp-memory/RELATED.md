# Where the critical fractions come from

[The original streaming preprint](../streaming-sar/paper.pdf) treats a broader class of sampled oscillatory filters with a spectral gap and a consistent extension beyond the cutoff. Its Theorem 1 gives rates for tolerances bounded below by a fixed multiple of $H^{-\kappa}$ with $0\le\kappa<1/2$. Section VI.A shows a failure of the volume prediction at the endpoint. The [chirp paper](paper.pdf) follows a scalar, single-branch family through that endpoint and the later transitions. It gives limiting fractions with the order fixed. The earlier rates, multichannel setting and radar calculations remain separate results.

## Small singular values

The unmasked half sweep is a rectangular Fourier submatrix up to phases and scaling. [Zhu et al., Theorem 1](https://arxiv.org/pdf/1707.05344#page=2) study spectral concentration and [Barnett, Theorem 1](https://arxiv.org/pdf/2004.09643v3#page=3) bounds its ill-conditioning. Here the support condition couples the two indices. Reversing rows instead produces a triangular Toeplitz matrix whose polynomial symbol changes with the dimension.

A fixed-symbol distribution theorem such as the [Avram–Parter formula](https://www.ece.mcmaster.ca/~schwam10/publications/MSjrnl8.pdf#page=2) controls normalized averages for specified test functions. [Splitting results for variable-coefficient Toeplitz matrices](https://doi.org/10.1016/j.jfa.2015.11.012) can isolate a fixed number of small singular values under nonvanishing hypotheses. [Pushnitski and Yafaev](https://arxiv.org/pdf/1508.04279#page=2) treat separated singular supports of fixed symbols. Here the number of values to resolve can grow proportionally to $H$, and the interior and endpoint contributions overlap in frequency. A perturbation tending to zero in norm can still change a positive fraction of the count at a falling threshold.

## From geometry to a count

[Schomerus and Tworzydło](https://www.lancaster.ac.uk/staff/schomeru/publications/schomerus2004quantum.pdf#page=2) decompose propagation by escape time. [Fagotti and Calabrese, equation (12)](https://arxiv.org/pdf/0804.3559#page=3) use a moving-interval overlap in a trace formula. [Savin, Schrohe and Sternin, equation (13)](https://arxiv.org/pdf/1612.02981#page=7) use shifts along an orbit. [Marklof and O'Keefe, Proposition 3.3](https://arxiv.org/pdf/nlin/0404038#page=8) and [Cordero, Nicola and Rodino, Theorem 3.3](https://arxiv.org/pdf/0710.3652#page=12) provide precedents for the transport and localization.

The least singular value of one displaced Jordan block follows from its determinant or from [Gong et al., Proposition 4.3](https://msp.org/involve/2016/9-3/involve-v9-n3-p13-s.pdf#page=16). The task in [Appendix A](reduction.tex) is to justify a sum of these finite blocks for the sampled matrix. At fixed order $j$ the comparison retains both the higher endpoint terms and a norm error of order $H^{-(j+1)/2}$ after an allowed rank loss. The limit in $H$ precedes removal of the area allowance. This order of limits gives no uniform rate as $j$ grows.

## From a count to a processor

The continuous-state obstruction uses the antipodal argument of [DeVore, Howard and Micchelli](https://doi.org/10.1007/BF01171759). [Andersson and Yehudayoff, Lemma 7](https://arxiv.org/pdf/2505.00181v3#page=7) give a Hankel rank lower bound for exact online convolution. In the present model the relevant directions are those with singular value strictly greater than the allowed gain error.

[Adamjan, Arov and Kreĭn](https://doi.org/10.1070/SM1971v015n01ABEH001531) give optimal Hankel rank approximation. See [Peller, Theorems 6.1–6.2](https://library.slmath.org/books/Book33/files/peller.pdf#page=17) for the unconstrained analytic part in the equivalent uniform approximation. [Halikias et al.](https://doi.org/10.1080/00207179.2010.498059) study lower-order Hankel approximation of finite filters. The [Nehari shuffle](https://doi.org/10.1109/78.149990) designs a finite filter of prescribed length. The balanced truncation [tail-sum estimate](https://eprints.maths.manchester.ac.uk/1224/1/APE_BT.pdf#page=7) counts multiplicities. A linear number of terms can lie on the current scale. This gives no corresponding estimate for a sum over distinct values.

Damping the Hankel approximant costs a logarithmic factor. This suffices between fixed transition exponents. At the transition itself a factor in the tolerance changes the limiting fraction. The [causal correction](causality.tex) pays for selected weak directions out of the gain budget before applying damping at a smaller error scale. [The companion paper](../hankel-dilations/paper.pdf) gives a pair of filters for which the full cut spectrum cannot determine the leading causal state.

[Replication instructions](METHODS.md) · [Catalogue](../../CONTENTS.md)
