# Why a clock can reduce the required state

The [streaming preprint](../streaming-sar/paper.pdf) bounds the information carried from a prefix into its future. The [chirp paper](../chirp-memory/paper.pdf) finds a class in which the singular-value count at such a cut gives the right leading dimension even for stationary linear processors. The [dilation paper](paper.pdf) asks where that inference can fail.

## What a single cut sees

[Andersson and Yehudayoff, Lemma 7](https://arxiv.org/pdf/2505.00181v3#page=7) apply Borsuk–Ulam to a continuous buffer for exact online convolution. Their output window includes the current output. Here a state is recorded after that output, and an error in the entire sequence is allowed. Restricting to strong singular directions uses the familiar obstruction in [DeVore, Howard and Micchelli, Theorem 3.1](https://doi.org/10.1007/BF01171759). Concatenating states at several times applies the obstruction to several silent windows on the same input. In the two-tap example this yields a growing lower bound even when every singular value at one cut lies below tolerance.

The difference between the Hankel norm and the full sequence gain is classical. See [Peller, Theorems 6.1–6.2](https://library.slmath.org/books/Book33/files/peller.pdf#page=17) for the rank constraint in Hankel approximation and [Dewilde and van der Veen, Theorems 8.7–8.8](https://doi.org/10.1007/BF01322544) for the time-varying setting. Information beyond singular values also appears in [inverse spectral theory](https://arxiv.org/pdf/1402.1716v1#page=7) and in [sharpness of the balanced truncation bound](https://arxiv.org/pdf/2011.07170v4#page=7). The scalar pair here has a common count of **zero** at 13. The positive-count example uses an extra channel. The paper leaves the positive-count scalar question open.

## What the clock buys

[Shamma and Dahleh](https://doi.org/10.1109/9.85063) study optimal disturbance rejection. [Miller](https://doi.org/10.1016/0005-1098(95)00200-6) trades order against period in stabilization. [Chen and Qiu](https://doi.org/10.1109/CDC.1996.573508) approximate periodic systems by time-invariant systems. [Farhood, Beck and Dullerud](https://farhood.aoe.vt.edu/Automatica_PERred.pdf) use lifting for periodic reduction.

In the present example the target is fixed. For each integer $J$ an interval of gain tolerances gives a stationary linear minimum of $d$ and a periodic linear minimum within one coordinate of $d/J$. The lower bound covers every continuous prefix encoder. Averaging the $2Jd$ shifts of the mask retains the error guarantee but yields a delay with exact order $d$. The distinction concerns order at fixed error, with storage charged between individual samples, including times inside a period.

## Where dilation enters

The topological coincidence used for constant strings is classical. See [Frick and Wellner, discussion following Corollary 6.4](https://arxiv.org/pdf/2309.14539#page=14) and the [cyclic Borsuk–Ulam theorem](https://arxiv.org/pdf/1008.1134#page=2). For the lower bound with a fixed linear state update, Section 4.1 uses a unit input block in the kernel of the map from that block to the next state. Each scalar multiple returns the state to zero. This permits a time-dependent nonlinear readout. The rational approximation argument gives an independent proof for stationary linear systems. The additional step for continuous encoders in Section 4 is causal. Once constant strings have equal states at each boundary, determinism extends this to arbitrary phase strings. Averaging the projected errors then produces one disk center for all sampled phases. This forces linear growth at every fixed tolerance below the enclosing radius, including the range where the single cut imposes no cost.

The [Fejér–Korovkin kernel](https://dergipark.org.tr/en/download/article-file/1371956#page=2) supplies the sine weights near the threshold. The two-tap example has matching orders there. The general nonlinear and linear lower bounds have different exponents. The estimates do not tell us whether the minima have different orders.

[Replication instructions](METHODS.md) · [Catalogue](../../CONTENTS.md)
