# Lean proofs for the companion preprints

[Theorem 1 of the chirp paper](../../preprints/chirp-memory/paper.tex#L127) is proved in [Chirp.Causal.quadratic_chirp](SectionFourRealization.lean). It gives the [three limits](#the-three-limits) for the original quadratic filter. [Equation (6)](#arbitrary-tolerances-in-section-5) extends the conclusion to arbitrary vanishing tolerances, including oscillatory ones. [Equation (7)](#later-transitions-in-section-6) gives the triangular law for late transitions and the iterated limit for the sampled quadratic filter. The [dilation paper](../../preprints/hankel-dilations/paper.pdf) and the other results of the [chirp paper](../../preprints/chirp-memory/paper.pdf) are partially formalized. To check the proofs, start at the repository root with elan and Python 3 installed.

```sh
cd lean
lake exe cache get
lake build > build-report 2>&1 && python3 ../examples/check_proofs.py build-report
```

The [catalogue](../formalization.yaml) names 900 companion declarations and 25 earlier ones. The check requires the exact list and permits only `propext`, `Classical.choice` and `Quot.sound`. An axiom check does not discharge a hypothesis in a theorem's type. See the scope below.

## Dilated filters

**Zero state.** [Direct.lean](Direct.lean) proves `Dilation.zero_iff` for all positive integer dilations, complex taps and nonnegative tolerances. The radius is specified by its two defining inequalities. A disk of radius $R$ contains the curve, and for every proposed center some point is at distance at least $R$. Given these inequalities, a scalar processor with no state exists exactly when $\tau\ge R$. The output map may depend arbitrarily on time and the current sample. The definition tests every finite input and every observation horizon containing the delayed tail. Finite Fourier sums prove the upper bound. Restricting to one residue class gives the lower bound without any topological premise.

**Growth below the radius.** [Dilation.lean](Dilation.lean) proves the induction from constant to arbitrary phase strings, projection, averaging and the finite convolution calculation. [Threshold.lean](Threshold.lean) constructs a prime grid and a finite horizon from $\tau<R$. The factor $K$ in $d\le K m$ is chosen before the dimensions and processor. The block state has dimension $m$ and the input block has dimension $d$. The hypothesis `Within` only tests complete output blocks on strings of unit input blocks. `linear_growth` proves the bound for complex-linear state transitions starting at zero and arbitrary block decoders. `continuous_growth` requires continuous constant-string boundary encoders and the explicit prime-orbit coincidence hypothesis `Cyclic`. [Stream.lean](Stream.lean) groups individual samples into blocks and transfers the gain bound, including delayed outputs. For time-dependent complex-linear updates from zero, `clocked_growth` allows arbitrary readouts. For fixed complex-linear updates, `stationary_lower` gives $m\ge d$ even with time-dependent nonlinear readouts. If $m<d$, a unit block in the kernel of the block-to-state map resets the state to zero for every phase. This supplies the common state directly.

**Minimum memory.** [Delay.lean](Delay.lean) proves existence of a smallest disk and constructs the exact $dL$-slot delay line. [Minima.lean](Minima.lean) combines the bounds in `Dilation.dilation`. At or above the radius both minima vanish. Below it a single positive integer $K$ works for every positive dilation, with $d/K\le m_{general}\le m_{linear}\le dL$ and $d\le m_{linear}$. Only the continuous nonlinear growth bound uses the external hypothesis.

[Orbit.lean](Orbit.lean) derives `Cyclic` from `SphereTheorem` by centering the orbit and checking dimension, equivariance and freeness. The latter sphere theorem is an explicit hypothesis. In the written argument a nowhere-zero map on the unit sphere would normalize to an equivariant map to a lower-dimensional sphere with free prime cyclic action, excluded by the [classical theorem stated by Singh, p. 2](https://arxiv.org/pdf/1008.1134#page=2). A zero-dimensional target is immediate.

**Stationary approximation.** [Stationary.lean](Stationary.lean) proves that any rational approximation of degree below $d$ on the unit circle with nonvanishing denominator gives a disk for the undilated curve. `degree_lower` rules out such an approximation at 13 for the two-tap example. The transfer-function reduction in this independent proof remains in prose. The direct reset proof above bypasses that step. `common_cubic` proves the determinant identities for both three-by-three Gram matrices. Extending the spectra to the full cuts still uses the paper's tensor argument.

**Delay 101 at tolerance 13.** [Four.lean](Four.lean) derives the four-state obstruction from the five observed output blocks, including the last tail block. `linear_processor` proves that linear block updates meeting the observed gain inequality require at least 26 complex state coordinates. `continuous_lower` gives the same lower bound with continuous encoders using the real antipodal theorem proved below. [Periodic.lean](Periodic.lean) implements the sample-by-sample recurrence with 26 complex slots and a prescribed clock. `processor` bounds the sum of squared errors over any finite set of output times by 169 times the input energy. `paper_output` identifies every output with the paper’s formula for inputs zero before startup. The mask repeats after 808 steps. The rotating slot addresses repeat after 10,504 steps. A sample is read before its slot is overwritten. The proof assigns a nonnegative energy credit to each phase of a chain and sums the resulting local inequalities. `zero_processor` checks the other filter's error with no state. These checks specialize to the stated example. The general interval results, the near-threshold estimates and the extension to multiple channels still require the written proofs.

**Topology.** [SphereAntipodes.lean](SphereAntipodes.lean) now supplies `Forecast.RealAntipodes` in the main build, so `Four.continuous_lower` also applies to continuous encoders without an external assumption. The [earlier topology build](../topology/README.md) uses a separate Lean version and an external dependency. The general prime cyclic theorem in the dilation argument remains an explicit hypothesis.

## Chirp paths

[Chirp.lean](Chirp.lean) proves the two-sided inverse formula for $dI+gS$ when $S^{n+1}=0$ and $d\ne0$. For a fixed path of length $n+1$, `inverse_limit` assumes $\|S^n\|=1$, $d_H\to0$, eventual nonzero $d_H$, $d_H/\varepsilon_H\to D$ and $g_H\to G\ne0$. It proves that the reciprocal inverse norm divided by $|\varepsilon_H|^{n+1}$ tends to $|D|^{n+1}/|G|^n$. `residual` checks the signed first-row term in equation (4), and `cancellation` proves that the leading correction in (5) cancels it in the scaled limit.

### Quadratic chirp transition

Use $n=j-1$ for the transition at $j/2$. The indices in `plateau` are the paper's plateau indices, starting at zero.

* [Interlace.lean](Interlace.lean) uses the original preprint’s definition of singular values. If the difference between two operators has gain at most $δ$ on the kernel of $K$, the first count above $t+δ$ is at most the second count above $t$ plus the rank of $K$. The proof intersects the first strong subspace with the kernel. The intersection cannot contain a nonzero vector in the second weak subspace.
* [PathTest.lean](PathTest.lean) connects the inverse formula to the actual count on a fixed finite path. Given the shift hypotheses above, eventual nonzero scales and the coefficient identity $|D|^j/|G|^{j-1}=α^{(j-1)/2}/(2\sin πv)^j$, all singular values eventually exceed $b|ε|^j$ exactly on the contributing side of a non-tie. This fixed-path result assumes a nonzero gain. [Section 3](#uniform-finite-paths-in-section-3) treats both sides uniformly and includes the inactive one-position case.
* [Transition.lean](Transition.lean) proves that each tie set has Lebesgue measure zero by reflecting the second half of the sine wave onto the first. Dominated convergence gives both endpoint limits of the curve. Integrating successive triangular functions gives $P_0=α/2$ and $P_j=1-α/(2j(j+1))$ for $j≥1$ and $0<α<1$. These integral results require no assumptions about processors.

**Status of the three limits.** [Section 4](#singular-value-count-in-section-4) proves the full quadratic chirp count directly from the sampled taps. It verifies `Bracket` with the cut on both sides, `Strong` for the first plateau and monotonicity at every horizon. Taking the middle count to be the cut itself gives `Between` by equality. The general deductions `critical` and `between_scales` then give the limits for $n_H/H$.

For the two processor minima, [the stable realization](#stable-causal-realization-in-section-4) gives the upper bound and [the continuous encoder argument](#lower-bound-for-continuous-encoders) gives the lower bound. These prove the corresponding `Bracket` and `Between` statements for the actual processors.

### Appendix A of the chirp paper

The finite reduction in [Sampled.lean](Sampled.lean), `Chirp.sampled_reduction`, starts from the reversed $2H$ by $2H$ cut of any tap sequence padded after lag $2H$. The original row is $2H-1-i$, so physical lag $2H-i+s$ equals $H-(n-s)$ with $n=i-H$. The sharp support check uses the stronger cutoff after $H$. The model uses arbitrary finite sets of integer input and output labels on each path. Forward, diagonal and return steps have shifts $1,0,-k$. Supply $k=j-1$ and include $\varepsilon^j$ in the return coefficient. For $j=1$ the two diagonal contributions add.

**Hypotheses of the general finite lemma.** Raw input and output synthesis maps $P,Q$ must fit in the cut windows. Their Gram defects have gain at most $e,f$ on the kernels of two supplied maps $K,L$. The column relation $AP-QM-F$ has gain at most $\delta$. The hypotheses bound individual taps by $C$ and each path’s sum of absolute coefficients by $m$.

**What Lean derives.** There are isometries $J,W$ and a decomposition $A=WMJ^*+R+D$ with

$$
\operatorname{rank}R\le 2H-N_{\rm in}+\operatorname{rank}F+\operatorname{rank}K+\operatorname{rank}L,
\qquad \|D\|\le \delta+(2H)^2 C e+fm.
$$

Here $N_{\rm in}$ is the model input dimension. The coarse polynomial bound on the cut suffices when the input Gram error decays faster than any power. Only that Gram error is amplified by the cut.

* [Replacement.lean](Replacement.lean) proves the isometry lemma of §A.4. The positive square root of the Gram matrix matches the synthesis norm. Extend the resulting isometry on its range and use $|s-1|\le |s^2-1|$ for each singular value. Projection onto the good kernel splits off the rank error. Zero singular values are allowed.
* [Reduction.lean](Reduction.lean) accounts for both replacements. [Assembly.lean](Assembly.lean) restores the omitted directions and proves preservation of strict counts at every nonnegative threshold under isometric embedding.
* [PathSum.lean](PathSum.lean) adds the counts of rectangular blocks of possibly different dimensions. Given the column relation for isometries, `path_transfer` proves both count inequalities with the norm allowance added to the threshold on the left and the rank allowance added to the count on the right.
* [FourierRows.lean](FourierRows.lean) proves orthonormality of the normalized cyclic characters at positive length. For any interval, frequency subset and kernel truncated to $[-K,K]$, the difference between convolution on zero-extended columns and multiplication by the truncated symbol vanishes outside two boundary strips. Its rank is at most $4K$ over all integer output rows, independent of the number of frequencies.

### Stationary and endpoint expansions in A.2

[SampledSymbol.lean](SampledSymbol.lean) proves the conditional estimate for the normalized half-line sum with samples $a(n/H)e(Hf(n/H)-nv)$. Write $L=N+1$ for the number of integrations by parts, with $N\ge1$. The paper uses $N$ for this total. Given the alias split and bounds below, the error after subtracting the scaled interior integral and the endpoint symbol satisfies

$$
|S_H-\sqrt H\,I_{\rm int}-d_H|\le 4M\sqrt H/H^L.
$$

Here $M$ bounds the sum of the two final amplitude integrals in absolute value after multiplication by $(1+|z|)^L$, uniformly in the alias $z$. The estimate is uniform over horizons and frequencies when the inputs have a common $M$. Taking $L=j+2$ gives the order used in the paper or better. Higher precision requires more boundary terms.

* [Aliases.lean](Aliases.lean) applies Poisson summation to the continuous paired difference with mesh $1/H$ and proves the scaling. [Endpoint.lean](Endpoint.lean) integrates on the half-line with the phase already scaled by $2\pi H$. The quotient includes $1/(2\pi i)$. [Paired.lean](Paired.lean) cancels the two initial boundary terms before summation. No separate absolute convergence of those two terms is used.
* [Boundary.lean](Boundary.lean) represents the later coefficients by expressions in smooth functions of $u$ and $(p(u)-v-z)^{-1}$. The recurrence gains one inverse factor per step. Differentiating in $v$ preserves at least that many factors. On a guarded open band the sums at orders $t\ge1$ have termwise derivatives and a summable majorant of order $(1+|z|)^{-t-1}$. [Mass.lean](Mass.lean) supplies a compact-support estimate away from the pole and the exponential reference chain.
* [Reference.lean](Reference.lean) sums the geometric reference and bounds the difference from the undamped denominator on compact bands avoiding the seam. [SymbolRate.lean](SymbolRate.lean) combines it with the retained terms. Each fixed frequency derivative of $d_H-H^{-1/2}D$ is bounded by $C_k\sqrt H/H^2$ for $H\ge1$, with fixed smooth coefficient data and uniform gaps.
* [Fresnel.lean](Fresnel.lean) proves the exact quadratic Fourier identity by removing Gaussian damping. [Moments.lean](Moments.lean) bounds the stationary error at derivative order $k$ by $8\pi^2 A_k/H$ when $A_k$ bounds the $L^1$ norms of $\partial_v^k B$ and $\partial_x^4\partial_v^k B$. [CompactSaddle.lean](CompactSaddle.lean) derives the needed bounds for a jointly smooth amplitude with common compact spatial support on a bounded open parameter set. It proves the exact quadratic change of variables and the derivative error relative to $e^{i\pi/4}a(v/\alpha)/\sqrt\alpha$ for the localized integral.

### Inactive bands from the quadratic taps

For $0<\alpha<s\le t<1$, [ChirpTaps.lean](ChirpTaps.lean) proves A.2 on the inactive interval $[s,t]$. The input is the Section 1 tap $h_k=H^{-1/2}\exp(i\pi\alpha k^2/H)$ at $1\le k\le H$, zero at larger lags. The direct term never enters the cut.

* **Which multiplier?** For $0\le n<H$, `chirpCoefficient` uses $h_{H-n}$ times the unit modulation $\exp(i\pi\alpha H)e(-\alpha(H-n))$. Negative indices vanish. The smooth taper equals one on $[0,1]$ and vanishes at and beyond $R=(1+s/\alpha)/2$, where $\alpha R<s$. It supplies only the coefficients at $n\ge H$. The reversed cut reads $n=i-H-s'$ for column $s'$ and row $i$, so $n<H$. The theorem `chirp_cut` recovers the original cut exactly after undoing that modulation for each lag. The estimates concern the finite Fourier sum of these extended coefficients. A hard truncation at $n=H$ would introduce a second endpoint.
* **What is uniform?** For each $L=N+1\ge2$, `inactive_chirp` gives a constant independent of the positive integer $H$ and $v\in[s,t]$ such that
  $$
  |S_H(v)-d_H(v)|\le C\sqrt H/H^L.
  $$
  The taper is fixed before choosing $L$ or $H$. With $L=j+2$, `inactive_A2` gives the paper's $C\varepsilon^{j+1}$ bound on an open neighborhood of $[s,t]$ inside $(\alpha,1)$. Here $g_H=0$. The theorem `inactive_leading` gives $S_H(v)=H^{-1/2}/(1-e(-v))+O(H^{-3/2})$. The smoothness and $O(H^{-3/2})$ estimates for each fixed frequency derivative in `chirpEndpoint_rate` concern $d_H-H^{-1/2}D$. The bound for $S_H-d_H$ is in value.
* **Where do the hypotheses go?** [TapChain.lean](TapChain.lean) constructs the two integration-by-parts chains and matches their boundary values to the coefficient recurrence. [TapSampling.lean](TapSampling.lean) verifies sample summability, mesh decay for Poisson at each fixed $H$, the paired integral identity and the integer translate gap. [Inactive.lean](Inactive.lean) proves a uniform mass bound and instantiates `sampled_expansion` with zero interior term. The general version uses a fixed smooth amplitude vanishing above $R$, a phase with smooth derivative $p$, $f(0)=p(0)=0$ and $0\le p\le b<s$ on $[0,R]$. Agreement near zero suffices to remove the taper from all retained endpoint coefficients.

### Quadratic A.2 on active and inactive bands

[QuadraticA2.lean](QuadraticA2.lean) proves the two-band estimate directly for the original quadratic chirp. Choose $0<s\le t<\alpha<r\le u<1$. The active interval is $[s,t]$, the inactive interval is $[r,u]$, and both use the same taper ending at $R=(1+r/\alpha)/2$. The set `openBands` enlarges both intervals while excluding $0,\alpha,1$ and keeping the inactive interval above $\alpha R$.

For every $L=N+1\ge2$, `quadratic_expansion` gives one constant for all positive integer horizons and all frequencies in this open set. With $L=j+2$, `quadratic_A2` gives the order in the paper.

$$
|S_H-U_H g_H-d_H|\le C_L\sqrt H/H^L,\qquad
|S_H-U_H g_H-d_H|\le C_j H^{-(j+1)/2}\quad(L=j+2).
$$

Here $U_H=e(-Hv^2/(2\alpha))$ on the active band and $U_H=e(-Hv)$ on the inactive band. The retained $g_H$ is the exact centered integral on the active band and zero on the inactive band. The retained $d_H$ is the same reference plus endpoint series as above.

* [Moving.lean](Moving.lean) proves joint smoothness of every integration-by-parts amplitude and quotient through the removed stationary point. All fixed mixed derivatives have a bounded integrable majorant independent of frequency. [ActiveAliases.lean](ActiveAliases.lean) uses this for the zero alias and proves a gap proportional to $1+|z|$ for all nonzero aliases. The removed interval stays away from zero, so the boundary recurrence uses the original data.
* [ChirpSaddle.lean](ChirpSaddle.lean) takes $X=\sqrt\alpha(x-v/\alpha)$. On an enlarged active interval $[s',t']$, the cutoff is one for $|\alpha x-v|\le m/4$ and zero for $|\alpha x-v|\ge m/2$, where $m=\min(s',\alpha-t')$. Its support is inside $0<x<1$, where the taper is one. Completing the square therefore leaves an exact factor independent of $v$. The Fresnel estimate gives $g=e^{i\pi/4}/\sqrt\alpha$ there.
* [ChirpFactors.lean](ChirpFactors.lean) and `quadratic_factors` prove smoothness and uniform derivative estimates on the same bands. For each fixed order the derivatives of $g_H-g$ and $d_H-H^{-1/2}D$ are $O(H^{-1})$ and $O(H^{-3/2})$, respectively. The derivatives of $g_H$ and $d_H$ are $O(1)$ and $O(H^{-1/2})$. The oscillatory remainder estimate is in value. The global multiplier bounds are $O(\sqrt H)$, including frequencies outside the guards.

**Compression and the optional correction.** [CutSymbol.lean](CutSymbol.lean) recovers the Fourier coefficients by integration with the positive sign $e(lv)$ and proves exact compression of $S_H$. The corrected case uses $k=j-1$ and a smooth complex $c$ supported in a fixed $[a,b]\subset(0,1)$. For $k>0$ assume $b<\alpha$ and $kb<\alpha$. [ReturnTail.lean](ReturnTail.lean) proves that the omitted coefficients of $c U_H^{-k}$ are bounded by $C_L/(H+|l|)^L$ for every fixed $L$, hence their absolute sum is $O(H^{-P})$ for every positive integer $P$. The retained indices are $-H\le l<H$ for $k=0$ and $-H\le l<0$ otherwise. The corrected taps are zero past physical lag $2H$. Theorem `ReturnBand.corrected_compression` bounds the gain of the difference from the full corrected compression by $C_P/H^P$, using two extra integrations to absorb the finite matrix bound.

**Scope.** These theorems take the frequency guards as input. The correction comparison applies to any $c$ satisfying the stated hypotheses. The [smooth correction](#smooth-correction-in-section-4) below supplies a specific cancellation function. The [quadratic packet proof](#from-quadratic-a2-to-a3-packets) below transfers the factors to A.3. The general nonlinear change of coordinates remains open.

### Smooth factors and localization in A.3

[Decay.lean](Decay.lean) integrates by parts with matching endpoint derivatives. For $p,K\ge1$, a periodic jet through order $p+1$ with last derivative bounded by $C$ gives a Fourier tail at most $4\cdot 2^{p+1}C/K^p$. [SmoothFactor.lean](SmoothFactor.lean) bounds the synthesis error on the kernel of a map of rank at most $4K$ by twice this tail bound times the input norm. The bound is independent of the number of retained frequencies. In particular $K=\lfloor\sqrt H\rfloor$ and arbitrarily high uniform derivative bounds give any fixed inverse power of $H$.

When the symbol equals one at the retained nodes, the sampled diagonal is the identity. This proves frequency localization directly, including after applying a common isometry. With the positive Fourier basis for inverse synthesis, use the reflected symbol $d(x)=\psi(-x)$ and nodes $-j/N$.

[Kernel.lean](Kernel.lean) identifies each transported convolution column with a Fourier integral given the isometry's multiplier action. With band support and a specified integrand it reduces to the band integral. [Nonstationary.lean](Nonstationary.lean) proves uniform decay by repeated integration by parts for a flat cutoff and regular velocity under the guard and variation bounds. [Localization.lean](Localization.lean) sums over all integer rows. With at most $H$ input sites and exterior entry bounds $B/(H+|n-s|)^{r+1}$ the additional norm error is at most $2B/H^r$.

[CrossGram.lean](CrossGram.lean) combines two isometries with orthogonal approximations and a contractive first approximation. The cross Gram matrix splits into a term with at most the sum of the two rank costs and an error bounded by the sum of the two gains.

### Chirp packets in A.3

[Packets.lean](Packets.lean) proves `GroupData.cross_bound` for the actual adjoint product of two transported synthesis maps. Fix a pair of groups with disjoint enlarged time windows or disjoint open frequency bands. For every positive integer $p$ there is a constant $C$ such that for all $H\ge1$ and all admissible samples,

$$
V_A^*V_B=R+E,\qquad \operatorname{rank}R\le 8(\sqrt H+1),\qquad
\|Ev\|\le C H^{-p}\|v\|.
$$

The constant may depend on both groups and $p$. The sample lengths and carrier counts may vary with $H$. We take $K=\lceil\sqrt H\rceil$ so $H\le K^2$. The ceiling changes the row allowance by at most four per packet relative to the floor in the paper.

* [Transport.lean](Transport.lean) constructs the Fourier isometry for a measurable real phase on the circle and every integer label. [Band.lean](Band.lean) uses $x=1-v$ on an interior band. On the active branch the reflected phase is locally $f(q(x))-(1-x)q(x)$ with $f'(q(x))=1-x$. Its derivative is $q(x)$. On the inactive branch the phase is $x-1$ and the velocity is one.
* [Cutoff.lean](Cutoff.lean) constructs a periodic smooth cutoff equal to one on any closed subinterval strictly inside the open band. It also proves the node and label guard tests. [Sweep.lean](Sweep.lean) derives the integral and its uniform decay for either branch. The position mask uses the time window enlarged by $h/2$. [Separation.lean](Separation.lean) projects onto the frequencies where the cutoff is nonzero. Both masks are contractive and separated masks have orthogonal ranges.
* [Slow.lean](Slow.lean) identifies the convolution packet with the Fourier product after transport. For a smooth extended symbol vanishing near the seam with derivative of order $2p+1$ bounded by $C$, the diagonal replacement on any row restriction costs at most $4(\sqrt H+1)$ ranks and gain $8\cdot2^{2p+1}C/H^p$ on the kernel of the edit.

**Scope.** The inputs are fixed guarded bands with a common measurable reflected phase, smooth $q$ on each band, and the active or inactive law above. Each sample has $1\le N\le H$, consecutive sites in the interval, and nodes where the cutoff equals one. The result is pairwise.

### From quadratic A.2 to A.3 packets

[SamplePacket.lean](SamplePacket.lean) applies the two-band expansion to the same `GroupData.Sample` used in `GroupData.localize` and `GroupData.cross_bound`. Fix one quadratic sweep with $0<\alpha<1$, a pair of guarded intervals as in A.2 and an A.3 band whose open interval reflects inside `Guards.region`. Fix the positive truncation index $n$ before choosing $H$. In `Guards.sharp_packet` and `Guards.corrected_packet`, $V_l$ denotes the transported synthesis with integer label $l$, and the diagonals are evaluated at the physical nodes $v_i=i/N$.

$$
\begin{aligned}
T_H V_l &= V_{l+1}\operatorname{diag}(g_H(v_i))
 + V_l\operatorname{diag}(d_H(v_i)) \\
 &\quad + H^{-(k+1)/2} V_{l-k}\operatorname{diag}(c(v_i)) + E + B,\\
\operatorname{rank} E &\le 16(\sqrt H+1),\qquad \|B\|\le C_n H^{-n}.
\end{aligned}
$$

The sharp operator omits the return term. The corrected operator uses the full return multiplier under the support hypotheses in A.2. Its compression to the corrected physical taps has the separate tail estimate in `ReturnBand.corrected_compression`. The smooth factor $d_H$ retains the endpoint terms for $L=n+1$ integrations. For $k=j-1$, `Guards.corrected_sample` uses $n=k+2=j+1$. The constant is uniform in the horizon and the sample. The same edit works before any output row restriction, and masking the rows preserves both bounds. The estimates concern one group.

* [Reflected.lean](Reflected.lean) chooses $v=(-x)\bmod 1$ on the circle. It gives $v=1-x$ on the interior, sends `freq j` exactly to $j/N$ and sends the seam to zero. `reflected_coeff` preserves the auxiliary lag, including negative lags. `rotor_sweep` identifies the A.3 rotor with $U_H^l$ for every integer $l$. `make_sweep` builds either branch with one common measurable phase, an inner node interval and a strictly larger open band.
* [LocalFactor.lean](LocalFactor.lean) extends the product $\psi(x)F_H(1-x)$ smoothly across the seam. The cutoff vanishes locally outside its open band. Inside, the $m$th derivative of the reflected factor carries $(-1)^m$. The product rule bounds each fixed derivative by a finite sum with constants independent of $H$. `SlowOn.localize` applies `slow_factor` and evaluates the diagonal at the original nodes.
* [GuardedFactors.lean](GuardedFactors.lean) builds the two bands and proves `Guards.transferred`. On the whole reflected period each fixed derivative of the localized $g_H,d_H,g_H-g,d_H-H^{-1/2}D$ has order $1,H^{-1/2},H^{-1},H^{-3/2}$ respectively. `fixed_slow` handles $c$. No derivatives of the oscillatory remainder are used.
* [LatticeSymbol.lean](LatticeSymbol.lean) constructs the multiplier action on the lattice and recovers the A.2 coefficient at $n_{\rm row}-s_{\rm input}$ on an impulse. [PacketExpansion.lean](PacketExpansion.lean) applies the expansion after inserting the cutoff. [PacketEdit.lean](PacketEdit.lean) and [QuadraticPacket.lean](QuadraticPacket.lean) use four edits of rank at most $4(\sqrt H+1)$ each, for the cutoff and the three slow factors. The cutoff uses one extra order to absorb the global $O(\sqrt H)$ bound. Intersecting the four kernels and projecting gives one linear edit. On an inactive band the forward term vanishes and only $k=0$ permits a diagonal return.

**Scope.** The sharp and corrected estimates apply to individual groups with nodes where the cutoff equals one. The following construction supplies these groups for the quadratic chirp.

### Guarded rectangles and density in A.1

[GuardedPackets.lean](GuardedPackets.lean) proves `Chirp.Rect.guarded_rectangles` for $0<\alpha<1$, fixed $k=j-1\ge0$ and every $\eta>0$. One finite family of disjoint half-open rectangles $J\times I$ works for all sufficiently large $H$. The input and output labels are constant throughout each rectangle. Their **combined multiplicity** integrated over the omitted region is less than $\eta$. The construction uses $q(v)=v/\alpha$ below $\alpha$ and $q(v)=1$ above it.

* [WindowMass.lean](WindowMass.lean) sums translates of $[0,q)$ to prove that each window has integral 2 in $y$ at every fixed $0<q\le1$. This handles the growing multiplicity near $v=0$. [Coverage.lean](Coverage.lean) identifies the actual omitted integral with the sum of the two deficits $2-\sum |J||I|\,\#\text{labels}$. Each deficit is strictly positive.
* [FrequencyGrid.lean](FrequencyGrid.lean) chooses one pair of A.2 guards, the integer label bound $S$, a time margin $h$, a fine mesh and a frequency trim, in that order. The initial exclusions, gaps and time trims each cost less than $\eta/3$. [SweepGrid.lean](SweepGrid.lean) realizes the reflected A.3 bands with $(S+1)|q-q_0|<h/4$ throughout each enlargement, where $q_0$ is the speed at its center.
* [Segments.lean](Segments.lean), [TimeGuards.lean](TimeGuards.lean) and [TimeMass.lean](TimeMass.lean) split at the endpoints and the tests $t-aq_0$ for $t=-1,0,1,2$ and $|a|\le S$. Trimming each end by $h$ and discarding short gaps costs at most $2h(2S+1)(2+4(2S+1))$ per window per retained frequency. The boundary tests also cover marks outside the interval.
* [Rectangles.lean](Rectangles.lean) guards the labels $a,a+1,a-k$. Distinct rectangle and label pairs have disjoint frequency enlargements or disjoint time windows after widening by $h/2$. `Plan.cut_windows` checks the integer windows $[0,2H)$ and $[-H,H)$ on those tubes. `Plan.cross`, `Plan.sharp` and `Plan.corrected` apply the pairwise Gram and single-group operator estimates to the constructed samples. The corrected estimate still requires `ReturnBand`.

[GridCount.lean](GridCount.lean) and [PacketGrid.lean](PacketGrid.lean) use every site $s/H\in I$ and every carrier $l/L\in J$, where $L$ counts the sites. The discrepancies from $H|I|$ and $H|I||J|$ are respectively less than 1 and 2. Eventually both column counts are strictly below $2H$ and their combined shortfall is less than $\eta H$.

[GridLimit.lean](GridLimit.lean) proves that the carrier sum of $f(l/L)$ divided by $H$ tends to $|I|\int_J f(v)\,dv$ for bounded real tests continuous almost everywhere on $J$. [CarrierLimit.lean](CarrierLimit.lean) sums over any fixed subfamily and proves the limit for the strict transition test at every positive threshold. A grid point may land on a tie.

### Quadratic assembly in A.4

[AppendixA.lean](AppendixA.lean) proves `Chirp.Rect.appendix_A`, the path reduction theorem for the quadratic chirp. For $0<\alpha<1$, fixed $k=j-1\ge0$ and $\eta>0$ it gives one finite plan of disjoint rectangles with constant input and output labels and combined omitted mass below $\eta$. The same plan works for every correction satisfying [`ReturnBand`](ReturnTail.lean), including zero. The theorem includes the density limit, uniform estimates for each fixed derivative order on the retained bands and, for all sufficiently large $H$,

$$
A=Y M X^*+K+E,\qquad
\operatorname{rank}K\le \eta H+C\sqrt H,\qquad
\|E\|\le C(H^{-1/2})^{j+1}.
$$

Here $A$ is the reversed, padded $2H$ by $2H$ cut in the phase convention of Appendix A. Both embeddings are linear isometries. The constants and the starting horizon may depend on the fixed parameters and correction. No frame, Gram estimate or column relation is required from the caller.

* [QuadraticCut.lean](QuadraticCut.lean) gives `quadratic_A1` for the physical taps and `sharp_A1` for the original chirp alone. [LagModulation.lean](LagModulation.lean) proves the pointwise tap identity and the change of coordinates. [NormalizedCut.lean](NormalizedCut.lean) transports the decomposition with the same $M$.
* [FrameLayout.lean](FrameLayout.lean) uses one slot for each rectangle and retained carrier. [PathEntries.lean](PathEntries.lean) identifies $M$ with the direct sum and proves the three entry tests. For each tile, regrouping by time label preserves the sum of squared norms.
* [PhysicalWindow.lean](PhysicalWindow.lean) and [ModulatedCut.lean](ModulatedCut.lean) identify the untruncated convolution between the two physical windows. [WindowEdit.lean](WindowEdit.lean) and [RawFrame.lean](RawFrame.lean) apply the position guards to the actual samples. [GlobalGram.lean](GlobalGram.lean) combines exact orthogonality within groups, separation between groups and the cost of restriction to the windows.
* [PathRouting.lean](PathRouting.lean) and [Exterior.lean](Exterior.lean) test all three shifts for **every** input label. [ExteriorCouplings.lean](ExteriorCouplings.lean) shows that a path entry involving an exterior input or output can only be a return. Both couplings with the common block are kept. The exterior-to-exterior corner vanishes since $kq<1$ wherever $c\ne0$. At $k=0$ the return adds to the diagonal.
* [ColumnEstimate.lean](ColumnEstimate.lean) and [GlobalColumns.lean](GlobalColumns.lean) sum the column errors over a fixed number of rectangle and label pairs. Their constants do not grow with the number of sampled frequencies. The correction for restricting the input uses one extra power of $H$ before convolution.
* [PolarAssembly.lean](PolarAssembly.lean) applies the finite reduction with one extra power on the input Gram estimate. [FullAssembly.lean](FullAssembly.lean) restores the omitted input directions at rank cost $2H-N_{\rm in}$, with an additional $O(\sqrt H)$ for the edits. Discarding the forbidden lags of the correction changes only the norm error.

[RankMargin.lean](RankMargin.lean) uses strict slack in the omitted input mass to absorb the square-root cost. `Plan.tight` and `Plan.normalized_tight` give the stronger eventual bounds $\operatorname{rank}K<\eta H$ and $\|E\|\le C/H^{j+1}$ for the chosen endpoint series. [CutCounts.lean](CutCounts.lean) transfers strict singular-value counts in both directions between the physical cut and the sum over paths. The same allowances work at every threshold $t\ge0$. [OccupiedBand.lean](OccupiedBand.lean) guarantees actual carriers eventually occur in any fixed open subinterval of the frequency domain of width at least $\eta/4$.

**Scope.** These are existence and asymptotic results for a fixed order and a fixed correction. They give no numerical starting horizon. The following section estimates the resulting singular values for the quadratic sweep. Nonlinear sweeps remain open.

### Uniform finite paths in Section 3

[SectionThree.lean](SectionThree.lean) proves `Chirp.Paths.section_three` for the [quadratic chirp](../../preprints/chirp-memory/causality.tex). For $0<\alpha<1$, fixed $j=k+1\ge1$ and $\eta>0$, it chooses one plan before the threshold and correction. On a tile the common labels run from $0$ to $n=m-1$. Singular values below use **one-based** indices. Lean uses `LinearMap.singularValues` starting at zero. All asymptotic estimates hold for sufficiently large $H$ with constants uniform over the retained tiles and their frequencies. The constants may depend on the plan, fixed correction and fixed threshold.

**Uncorrected block.** [PathSingle.lean](PathSingle.lean), `Shape.bidiagonal`, applies at every finite length, including rectangular paths with exterior inputs and outputs. Write $d=d_H$, $g=g_H$, $r=|d/g|$, $R=|d|r^{m-1}$ and $T=\sum_{a=0}^{m-1}r^{2a}$. For $m>1$ assume $g\ne0$. For $m=1$ use $R=|d|$ and $T=1$. Set $r=0$ if $g=0$ in this case. Then

$$
 \bigl|\sigma_i-\lvert g\rvert\bigr|\le |d|\quad(1\le i<m),\qquad
 \frac{R}{T}\le\sigma_m\le\frac{R}{\sqrt T},\qquad
 |\sigma_m-R|\le Rr^2.
$$

All later values are zero. The rank is $m$ if $d\ne0$. The last-value estimate uses the geometric progression of input coordinates when output rows $1,\ldots,n$ vanish. Conversely, for $y=Ax$ and $\rho=-d/g$ (zero when $g=0$), the identity $d\rho^a x_a=\sum_{i=0}^a\rho^i y_i$ gives $R\|x\|\le T\|y\|$ on the common input subspace by Cauchy–Schwarz. See [PathCoercive.lean](PathCoercive.lean), [PathPivot.lean](PathPivot.lean) and [PathSharp.lean](PathSharp.lean). [PathMinMax.lean](PathMinMax.lean) converts subspace and kernel estimates into ordered singular values and rank approximations.

**Uniform estimates.** [TileSpectrum.lean](TileSpectrum.lean) derives the coefficient bounds from Appendix A. [PathWeight.lean](PathWeight.lean) identifies the modulus of the signed leading pivot with $W_m(v)=\alpha^{(m-1)/2}/(2\sin(\pi v))^m$. [UniformSharp.lean](UniformSharp.lean) uses the full endpoint series. With $\varepsilon=H^{-1/2}$ it gives

$$
 \sigma_i=|g_H|+O(\varepsilon)\quad(i<m),\qquad
 \sigma_m=\varepsilon^m W_m(v)\bigl(1+O(1/H)\bigr).
$$

The squared ratio in the finite bound and the two extra powers of $\varepsilon$ in [the pivot error](WeakEstimate.lean) yield the $1/H$ rate. [SharpCounts.lean](SharpCounts.lean) counts directions strictly above $b\varepsilon^j$ for $b>0$. Each path contributes $m$ for $m<j$ and $m-1$ for $m>j$. At $m=j$ it contributes $j-1$ plus the test $W_j(v)>b$ whenever $|W_j(v)-b|>C/H$. Let $P_H(b)$ sum this prediction over the slots. [SharpCutCounts.lean](SharpCutCounts.lean) bounds the count $N$ on the original sampled cut, including possible ties, by

$$
 P_H(b+C/H)-\eta H<N<P_H(b-C/H)+\eta H.
$$

**Corrected paths.** Fix a smooth $c$ supported in $[l,u]\subset(0,1)$, with $u<\alpha$ and $ku<\alpha$ if $k>0$. Let $D$ and $G$ denote the endpoint and stationary leading coefficients. At $m=j$ write $a=c+(-1)^kD^j/G^k$, with denominator one at $k=0$. For $m=j>1$ the tile is active, so $G\ne0$. [UniformReturn.lean](UniformReturn.lean) gives the following estimates for the matrix with return $\varepsilon^j c$. The first $m-1$ values still differ from $|g_H|$ by $O(\varepsilon)$. All values after $\sigma_m$ are $O(\varepsilon^{j+1})$.

| Common positions | Last common singular value $\sigma_m$ | Sufficient rank at error $O(\varepsilon^{j+1})$ |
|---|---|---|
| $m<j$ | $\varepsilon^m W_m+O(\varepsilon^{m+1})$ | $m$ |
| $m=j$ | $\varepsilon^j\lvert a\rvert+O(\varepsilon^{j+1})$ | $m-1$ if $a=0$, else $m$ |
| $m>j$ | $O(\varepsilon^{j+1})$ | $m-1$ |

[ShortReturn.lean](ShortReturn.lean) bounds the residual from both exterior couplings by a constant times $|\varepsilon^j c|^2/R$ when $R>0$. On a short path with nonzero return, $kq<1$ forces $m=k$. For $m\ge j$, [ReturnUpper.lean](ReturnUpper.lean) estimates the first and exterior outputs on the kernel of rows $1,\ldots,n$. [ResonantLower.lean](ResonantLower.lean) tests the common inputs at $m=j$. [SignedResidual.lean](SignedResidual.lean) separates the $O(\varepsilon^{j+2})$ scalar substitution error from the $O(\varepsilon^{j+1})$ error for the singular value. [ReturnCounts.lean](ReturnCounts.lean) uses $\lvert a\rvert$ for the corrected tie test with margin $C\varepsilon$.

[PathBudget.lean](PathBudget.lean) sums the rank charges. The actual corrected cut admits an approximation of rank less than this sum plus $\eta H$ with operator error at most $C\varepsilon^{j+1}$. This approximation concerns the corrected finite cut.

### Singular-value count in Section 4

[SectionFour.lean](SectionFour.lean) proves the $n_H$ part of the quadratic chirp theorem in the [paper](../../preprints/chirp-memory/paper.tex). The inputs to `Chirp.Counts.section_four` are just $0<\alpha<1$ and $b>0$. For each fixed integer $j\ge1$,

$$
\lim_{H\to\infty}\frac{n_H(bH^{-j/2})}{H}
=P_{j-1}+\int_0^1 L_j(q(v))\,\mathbf{1}_{\{b(2\sin\pi v)^j<\alpha^{(j-1)/2}\}}\,dv.
$$

For every fixed $j\ge0$ and $j/2<\kappa<(j+1)/2$, the limit at $bH^{-\kappa}$ is $P_j$. Here $P_0=\alpha/2$ and $P_j=1-\alpha/(2j(j+1))$ for $j\ge1$. The count uses complex singular values with multiplicity. It concerns a single past-to-future cut.

**Matrix and indexing.** [HankelCount.lean](HankelCount.lean) defines `number` as the cardinality of the indices $0\le i<H$ at which mathlib’s singular value exceeds the tolerance. Its matrix is $(h_{r+s+1})_{0\le r,s<H}$ with [the original taps](ChirpTaps.lean). [Zero extension](CountEmbedding.lean) maps the columns to the first $H$ coordinates and the rows to the reversed last $H$ coordinates. The resulting operator is exactly the sampled cut from Appendix A. The strict counts agree at every nonnegative tolerance, including zero.

**Integrating path lengths.** Put $k=j-1$, $q=\min(v/\alpha,1)$ and let $m$ be the number of common positions. For $0<y<q$ the [common labels](CountLengths.lean) give $m\ge j$ precisely when $y+kq<1$. This tail has length $T_j(q)=\min(q,(1-kq)_+)$, and the set with $m=j$ has length $L_j=T_j-T_{j+1}$. Summing the tails gives [the integral of $m$](CountRows.lean) equal to one. The sum is finite at each $q>0$ and its cutoff may grow as $q$ tends to zero. For a frequency test $z$, the [path contribution](CountIntegrals.lean) is

$$
m-\mathbf{1}_{\{m\ge j\}}+z(v)\mathbf{1}_{\{m=j\}}.
$$

[CountTests.lean](CountTests.lean) identifies the strict test with Section 3’s prediction. Taking $z=0$ and $j=1$ counts just the strong values.

**Passing to the limit.** [CountTiles.lean](CountTiles.lean) and [CountRetained.lean](CountRetained.lean) integrate the contribution on the disjoint guarded rectangles. A missed path costs at most its input label count. Thus the [lost integral](CountDeficit.lean) is at most the input deficit $2-M_{\rm in}$, where $M_{\rm in}$ is `P.mass 0`. The deficit is strictly below $\eta$ on a good plan. [CountDensity.lean](CountDensity.lean) gives convergence of the normalized prediction on that plan by the rectangle density theorem. The test is Riemann integrable because its ties have measure zero. Individual nodes may hit a tie.

[CountMarginsFixed.lean](CountMarginsFixed.lean) bounds the count using any two fixed comparison levels enclosing $b$ once $C/H$ is small enough. The [two one-sided limits](CountContinuity.lean) use the strict and inclusive tests, whose integrals agree. [CountCritical.lean](CountCritical.lean) chooses each fixed level and mass budget before passing to large $H$. [CountStrong.lean](CountStrong.lean) shows that the strong path values converge uniformly to $1/\sqrt\alpha$ on each fixed plan. [CountPlateau.lean](CountPlateau.lean) uses this to reach the first plateau and proves all intermediate powers by monotonicity. The same first plateau holds at any fixed $0<t<1/\sqrt\alpha$.

**Uniformity.** [CountUniform.lean](CountUniform.lean) allows any rescaled threshold $b_H\to b>0$. For fixed $\alpha$ and $j$, convergence is uniform for $b$ in any compact subset of $(0,\infty)$. This does not give a finite-horizon error rate or uniformity in $j$.

### Smooth correction in Section 4

[SectionFourCorrection.lean](SectionFourCorrection.lean) proves `Chirp.Correction.section_four_correction` for the [quadratic chirp](../../preprints/chirp-memory/causality.tex). Fix $0<\alpha<1$, $j=k+1\ge1$, $b>0$ and any $x>F_j^{>}(b)$. Write $\varepsilon=H^{-1/2}$. There are fixed $0<2\delta<b$, a smooth compactly supported function $c$ and a constant $C$ such that, for every sufficiently large $H$, some integer $n$ has all of the following properties.

* $n/H<x$. The ordinary $2H$ by $2H$ Hankel matrix of the corrected taps is within $C\varepsilon^{j+1}$ in operator norm of a matrix of rank at most $n$. The singular value at zero-based index $n$ satisfies the same bound.
* Changing the taps costs at most $(b-\delta/2)\varepsilon^j$ in gain on the full sequence space $\ell^2(\mathbb Z)$. The direct coefficient can be arbitrary if it is preserved.
* With $M=2H$ and $\rho=\exp(-1/M)$, the sum of this gain bound and $\rho^{-2M}\operatorname{arctanh}(\rho)C\varepsilon^{j+1}$ is strictly below $b\varepsilon^j$.

[MaskCertificate.lean](MaskCertificate.lean) records these conclusions together. The fixed-margin theorem `fixed_correction` allows any strip budget $\nu>0$. It chooses one $c$ before the rectangle budget $\eta>0$ and proves the rank bound with $x=F_j^{>}(b-2\delta)+\nu+\eta$. Continuity at $b$ gives the first statement. Neither form gives a numerical starting horizon.

**Construction and sign.** [MaskBand.lean](MaskBand.lean) identifies the positive layer $L_j(q(v))>0$ on $0<v<1$ as $A<v<B$, where $A=\alpha/(k+2)$, $B=1$ for $k=0$ and $B=\alpha/k$ otherwise. [MaskDesign.lean](MaskDesign.lean) chooses $0<4w<B-A$ and $8w<\nu$. The [spatial cutoff](MaskCutoff.lean) vanishes within $w$ of $A,B,\alpha$ and outside the layer. Its core, where $\zeta=1$, consists of the points inside the layer at distance at least $2w$ from all three. The [omitted strips](MaskSupport.lean) have total length at most $8w$. The [level cutoff](MaskLevel.lean) uses the paper's flat exponential at its stated scale. [MaskCorrection.lean](MaskCorrection.lean) proves the signed formula

$$
c(v)=(-1)^j\zeta(v)\theta(W_j(v))D(v)^j/g(v)^{j-1}.
$$

For $j=1$ the denominator is one even off the sweep. [MaskInterior.lean](MaskInterior.lean) gives the exact nonzero set, a bound for each derivative and the speed margins for $k>0$. On the closed support, $1/(k+2)+w/\alpha\le q(v)\le1/k-w/\alpha$ in that case. [MaskCancellation.lean](MaskCancellation.lean) bounds $|c|$ by $b-\delta$ and proves that the critical residual vanishes exactly on the core where $W_j\le b-2\delta$. The outer equality $W_j=b-\delta$ turns the correction off.

**Physical gain.** [MaskLags.lean](MaskLags.lean) keeps exactly the allowed indices $l=H-d$. A change can occur only for $1\le d\le 2H$, with $d>H$ required for $k>0$. [MaskReturn.lean](MaskReturn.lean) reconstructs the periodic return symbol $C_H=cU_H^{-k}$ including the seam. [MaskTransfer.lean](MaskTransfer.lean) accounts for lag reversal and the modulation back to the original taps. In the paper's convention the normalized change differs from $\varepsilon^j e(-Hv)C_H(-v)$ by at most $C_N\varepsilon^j H^{-N}$ uniformly in frequency for every positive integer $N$, by [MaskError.lean](MaskError.lean). [MaskFIR.lean](MaskFIR.lean) identifies multiplication of Fourier series with the time-domain convolution at every integer. [MaskGain.lean](MaskGain.lean) and [MaskDirect.lean](MaskDirect.lean) give the sequence bound, including the original length and shared direct tap.

**Integrated rank.** [MaskTest.lean](MaskTest.lean) checks Riemann integrability even when individual nodes meet a threshold. [MaskExcess.lean](MaskExcess.lean) proves the exact integrated path charge

$$
\mathrm{cost}=F_j^{>}(b-2\delta)
  +\int_{\{0<v<1,\ \zeta(v)\ne 1,\ W_j(v)\le b-2\delta\}} L_j(q(v))\,dv.
$$

The excess lies in $[0,8w]$ by [MaskCost.lean](MaskCost.lean). [MaskRanks.lean](MaskRanks.lean) matches the charged rank on each path. On a fixed good plan the sum divided by $H$ tends to a number in $(\mathrm{cost}-\eta,\mathrm{cost}]$. Restoring the exterior and omitted positions gives the corrected cut approximation. [MaskHankel.lean](MaskHankel.lean) removes the row reversal and checks the singular value and matrix error in the original order. This gives an upper bound on the minimal rank at that error.

### Stable causal realization in Section 4

[Chirp.Causal.conversion](CausalConversion.lean) proves the [conversion lemma](../../preprints/chirp-memory/causality.tex#L92) for a scalar filter supported on lags $0,\dots,M$. Given any rank-at-most-$n$ approximation to the cut with operator error $\lambda$ and any $0<\rho<1$, it produces a stationary linear processor using at most $n$ complex coordinates. The zero-input state map has Euclidean norm at most $\rho$. The direct tap is exact. The gain error on the entire causal sequence is at most

$$
\rho^{-2M}\operatorname{arctanh}(\rho)\lambda.
$$

**From matrix rank to Hankel rank.** [CausalWeights.lean](CausalWeights.lean) scales row $i$ by $\rho^{-i}$ and column $s$ by $\rho^{-s-1}$. Thus tap $i+s+1$ receives the right weight at a cost of at most $\rho^{-2M}$ on the operator error. The given approximating matrix can be arbitrary. [CausalAAK.lean](CausalAAK.lean) proves the finite-filter case of [Adamjan–Arov–Kreĭn](../../preprints/chirp-memory/references.tex#L4) needed to obtain a Hankel approximant. It includes zero and repeated singular values.

* On $\ell^2(\mathbb Z)$ let $S$ be the right shift, $P$ keep indices $\ge0$ and $Q$ keep indices $\le0$. For the Laurent operator $L$ with column $(L\delta_0)_i=h_{i+1}$ on $0\le i<M$ and zero elsewhere, $A=PLQ$ is the cut after reversal of the past and padding by zeros. Both projections include zero because the column already starts at lag one. See [CausalPadding.lean](CausalPadding.lean).
* For the singular value $t$ at zero-based index $n$, the case $t=0$ follows by exact rank. For $t>0$, [CausalSeed.lean](CausalSeed.lean) chooses a right singular vector $v$ with the smallest possible support interval $[1-d,0]$. Write $U,V$ for the finite Laurent polynomials with columns $Av,v$. The columns of $R=LV-U$ and $D=L^*U-t^2V$ lie strictly in the past and strictly in the future respectively. Then $U^*U-t^2V^*V=D^*V-U^*R$ is self-adjoint with a strictly past column, hence zero. [CausalGram.lean](CausalGram.lean) and [CausalExtension.lean](CausalExtension.lean) extend $Vx\mapsto Ux$ by zero on the orthogonal complement of the range and by continuity. This gives a shift-commuting error $E$ with $EV=U$ and $\|E\|\le t$.
* For $y$ in the range of $P(L-E)Q$, put $f=Sy$ and $z=Vf$. [CausalPair.lean](CausalPair.lean) gives support through zero for $z$ and $A^*Uf=t^2z$. The support starts no earlier than $2-d$. Thus $\|Az\|^2=t^2\|z\|^2+\|Az-Uf\|^2$. For nonzero $z$, equality with $t^2\|z\|^2$ would give a shorter singular vector. The map $y\mapsto z$ is injective by the first nonzero coefficient in a product. [CausalStrict.lean](CausalStrict.lean) and [CausalRank.lean](CausalRank.lean) now bound the dimension by the strict count above $t$, hence by $n$. The argument proves finite dimensionality explicitly.

**Gain and state.** [CausalGeometric.lean](CausalGeometric.lean) tests finite squares of the error against two geometric vectors. [CausalRadial.lean](CausalRadial.lean) bounds the radial derivative by $\|E\|/(1-r^2)$ and [CausalIntegral.lean](CausalIntegral.lean) integrates up to $\rho$. In an $N$ by $N$ square the $d$ terms of anti-diagonal $d\le N$ cancel the divisor $d$ from integration. [CausalRadialFIR.lean](CausalRadialFIR.lean) obtains the correct initial taps with a common gain bound by Parseval. Agreement on successively longer output prefixes proves the [full sequence estimate](CausalGain.lean), including the infinite tail.

With $K=L-E$ for the weighted taps, the state space is the range of $PKQ$. [CausalState.lean](CausalState.lean) proves invariance under $PS^{-1}$ and contraction after damping. [CausalCoordinates.lean](CausalCoordinates.lean) and [CausalMachine.lean](CausalMachine.lean) use an orthonormal basis to put the following zero-start recursion into complex scalar coordinates.

$$
\widehat y_t=s_t(0)+h_0x_t,\qquad
s_{t+1}=\rho(PS^{-1}s_t+x_t PK\delta_0).
$$

[SectionFourUpper.lean](SectionFourUpper.lean) applies the conversion to the corrected cut with $M=2H$ and $\rho=\exp(-1/M)$. [MaskMargin.lean](MaskMargin.lean) and [MaskBudget.lean](MaskBudget.lean) ensure that the gain cost fits the remaining tolerance. For each fixed $x>F_j(b)$ and all sufficiently large $H$, a single stable stationary processor for that filter achieves $m/H<x$ at the original tolerance $bH^{-j/2}$.

### Lower bound for continuous encoders

[CausalTail.lean](CausalTail.lean) proves that the finite-horizon inequalities in the processor model are equivalent to summability and the required squared-error bound over all output times for every finite input. [CausalHistory.lean](CausalHistory.lean) feeds the reversed past and then zeros. [CausalEncoder.lean](CausalEncoder.lean) recovers a continuous prefix encoder and a forecast from its state. [CausalLower.lean](CausalLower.lean) applies the finite cut lower bounds. The readout may be discontinuous. The stationary linear case uses a kernel argument.

For the general case, [SphereAntipodes.lean](SphereAntipodes.lean) proves the real Borsuk–Ulam statement required by [Antipodes.lean](../streaming-sar/Antipodes.lean). If a continuous map $S^n\to\mathbb R^n$ separated all antipodes, the difference of its values at opposite points would never vanish. [SphereSigns.lean](SphereSigns.lean) uses the sign and index of a largest absolute coordinate to label points after normalization. Opposite labels occur at opposite points. Sufficiently close points on any compact set away from zero cannot have opposite labels.

* [SphereFan.lean](SphereFan.lean) builds coordinate hemispheres by coning over the two halves of each equator. [SphereSubdivision.lean](SphereSubdivision.lean), [SphereMesh.lean](SphereMesh.lean) and [SphereAxes.lean](SphereAxes.lean) show that repeated barycentric subdivision preserves the boundary rule, stays away from zero on each face and makes the simplices arbitrarily small.
* [SphereParity.lean](SphereParity.lean) starts with the indicator of the empty face. At each step take the sum over single-vertex deletions modulo two and keep it only when the least label index has positive sign. On a simplex with no opposite labels, adding the value on its antipode restores the whole deletion sum. [SphereObstruction.lean](SphereObstruction.lean) uses the equator rule to propagate an odd count from a point. In dimension $n$ the $n+1$ vertices have just $n$ unsigned labels. A repeated label forces the count to vanish, a contradiction.

### The three limits

For every scalar filter with positive lag bound $M$ and every $\tau\ge0$, [CausalFinite.lean](CausalFinite.lean) proves the finite comparison from Section 1. Both counts use strict inequality on the original cut.

$$
n_M(\tau)\le m_M(\tau)\le m_M^{\mathrm{lin}}(\tau)
\le n_M(\tau/\Lambda_M),\qquad
\Lambda_M=e^2\operatorname{arctanh}(\exp(-1/M)).
$$

The threshold shift can change the critical fraction. For the quadratic chirp, [CausalSandwich.lean](CausalSandwich.lean) combines the count lower bound with the corrected upper bound at the same tolerance. [SectionFourRealization.lean](SectionFourRealization.lean) concludes [Theorem 1](../../preprints/chirp-memory/paper.tex#L127) for every $0<\alpha<1$, fixed $b>0$ and any sequence of direct taps. For $\tau=bH^{-\kappa}$, divide each of the three quantities by $H$. At fixed $\kappa=j/2$ with $j\ge1$ they converge to $F_j(b)$. At fixed $j/2<\kappa<(j+1)/2$ with $j\ge0$ they converge to $P_j$.

The conclusion is asymptotic. It gives neither equality at finite $H$ nor an explicit starting horizon. The [smooth-sweep extension](../../preprints/chirp-memory/smooth.tex) beyond the quadratic case and the [finite integer certificate](../../preprints/chirp-memory/METHODS.md) have separate arguments.

### Arbitrary tolerances in Section 5

[Chirp.Schedule.equation_six](SectionFive.lean) proves [equation (6)](../../preprints/chirp-memory/consequences.tex#L21) for the original quadratic taps. Fix $0<\alpha<1$ and allow any sequence of direct coefficients. For any eventually nonnegative $\tau_H\to0$, each of $n_H,m_H,m_H^{\mathrm{lin}}$ at $\tau_H$, divided by $H$, differs from

$$
S_H(\tau_H)=P_0+\sum_{j\ge1}\int_0^1 L_j(q(v))\,\mathbf 1_{\{\varepsilon^j W_j(v)>\tau_H\}}\,dv
$$

by a quantity tending to zero. The fractions can oscillate. For $\alpha=1/2$, take $\tau_H=H^{-1/3}$ on even horizons and $\tau_H=1/(4\sqrt H)$ on odd horizons. Each fraction and the sum then tend to $1/4$ through even horizons and $7/8$ through odd ones.

**Series.** [ScheduleLayers.lean](ScheduleLayers.lean) uses $k=j-1$. For the quadratic chirp, $\varepsilon=1/\sqrt H$, $q(v)=\min(v/\alpha,1)$ and $W_j(v)=\alpha^{(j-1)/2}/(2\sin(\pi v))^j$ on $0<v<\alpha$. For $\alpha\le v<1$, use this formula for $j=1$ and zero for $j>1$. Each term is between zero and $P_j-P_{j-1}$. [ScheduleSeries.lean](ScheduleSeries.lean) sums these bounds by telescoping. [ScheduleFormula.lean](ScheduleFormula.lean) proves $S_H(0)=1$ for $H>0$ and bounds the tail after $J$ terms by $1-P_J$, even with ties. [ScheduleQuadratic.lean](ScheduleQuadratic.lean) makes the bound $\alpha/(2J(J+1))$ for $J\ge1$.

**Uniform comparison.** At a fixed probe $\tau=b\varepsilon^j$ with $b>0$, [ScheduleCritical.lean](ScheduleCritical.lean) proves that the sum tends to $F_j(b)$. Earlier layers saturate, the tested layer keeps its strict threshold and the contribution of later layers tends to zero. [ScheduleTies.lean](ScheduleTies.lean) proves continuity of each critical curve when every positive level has zero mass weighted by $L_j$. The quadratic weights satisfy this condition. [ScheduleGrid.lean](ScheduleGrid.lean) takes a finite grid of target fractions between $P_0$ and one. Each open gap contains a critical value $F_j(b)$. For every tolerance, comparison with the corresponding probe bounds one side or the other by monotonicity. [ScheduleUniform.lean](ScheduleUniform.lean) applies the argument in both directions to the series and the bounds from [ScheduleProcessors.lean](ScheduleProcessors.lean). No limit of any rescaled tolerance is required.

**Strength and scope.** `uniform_quadratic` gives a common absolute error tending to zero over every fixed interval $0\le\tau\le B<1/\sqrt\alpha$ and all direct terms. This strengthens the vanishing-schedule statement. `uniform_truncated` shows that for any prescribed accuracy, one finite layer cutoff suffices for all sufficiently large horizons and every larger cutoff. The proof gives no convergence rate, control at the upper endpoint $1/\sqrt\alpha$, or relative accuracy for a shrinking jump. [SchedulePlateaus.lean](SchedulePlateaus.lean) also proves the between-scale and faster-than-every-power comparisons without a no-ties assumption.

**Other filters.** [ScheduleFilter.lean](ScheduleFilter.lean) proves the implication for scalar finite filters given the layer assumptions, zero weighted tie mass, the two outer estimates in [equation (2)](../../preprints/chirp-memory/smooth.tex#L27) and a lower bound of $P_0$ on the liminf of the cut fraction at one positive tolerance. Proving those analytic estimates for general smooth sweeps remains separate.

### Later transitions in Section 6

[Chirp.Shape.equation_seven](SectionSix.lean) proves [equation (7)](../../preprints/chirp-memory/consequences.tex#L28). Use the [one-based symbols](ShapeSymbols.lean) of [Section 2](../../preprints/chirp-memory/smooth.tex), set $B_j=W_j(p(1/j))$ and $\Delta_j=P_j-P_{j-1}$, and measure the threshold on a natural log scale. For either $>$ or $\ge$,

$$
R_j^\diamond(s)=\frac{F_j^\diamond(B_j e^s)-P_{j-1}}{\Delta_j}
\longrightarrow T(s)=\int_{-1}^1(1-|x|)\mathbf 1_{\{x<-s\}}\,dx.
$$

The [limiting fraction](ShapeTriangle.lean) is one for $s\le-1$, $1-(1+s)^2/2$ on $[-1,0]$, $(1-s)^2/2$ on $[0,1]$ and zero for $s\ge1$. The sign of the displacement matters. Raising the tolerance can only decrease the retained fraction.

**Hypotheses and sizes.** [Sweep](ShapeSweep.lean) takes real $p=f'$ of class $C^2$ and a nonvanishing complex amplitude $a$ of class $C^1$ at every point of $[0,1]$, with $p(0)=0$, $p'>0$ and $p(1)<1$. The constructor `Sweep.ofPhase` takes a $C^3$ phase. Write $\beta=p'(0)$. For $j\ge2$ the [relative errors](ShapeHeights.lean) in approximating $1-P_j$ and $\Delta_j$ by $\beta/(2j(j+1))$ and $\beta/(j(j^2-1))$ are bounded by $C/j$ for a constant depending on the sweep. [Both formulas are exact](ShapeAreas.lean) when $p(q)=\alpha q$.

**An exact change of variables.** For $j\ge2$, use $x=j-1/q$ on the support of $L_j$. The [tent identity](ShapeTent.lean) gives $L_j(q)=q(1-|x|)$ on $-1<x<1$. The inverse $q=1/(j-x)$ has derivative $q^2$. Thus [substitution](ShapeChart.lean) transforms $j^3 L_j(q(v))\,dv$ into $(jq)^3 p'(q)(1-|x|)\,dx$. This density is uniformly bounded and tends to $\beta(1-|x|)$. Its mass tends to $\beta>0$.

**Why the same threshold appears.** Put $M(q)=|a(q)|/\sqrt{p'(q)}$ and $z(q)=2\sin(\pi p(q))M(q)$. Then $W_j(p(q))=M(q)(|a(0)|/z(q))^j$. For $q_0=1/j$, the identity $j(q_0-q)=-xq$ gives

$$
j\left(\frac{z(q_0)}{z(q)}-1\right)
=-x\,\frac{\operatorname{sec}(z;q,q_0)}{\operatorname{sec}(z;0,q)}\longrightarrow -x,
$$

where each secant slope tends to $z'(0)>0$, with the derivative used on the diagonal. Hence the [weight ratio](ShapeRatio.lean) tends to $e^{-x}$. The test converges away from $x=-s$. [Dominated convergence](ShapeIntegral.lean) gives [the limit](ShapeLimit.lean) even for displacements tending to $s$. Near zero, the sine chord and $z$ both increase, so the active weight decreases on the contributing interval for every sufficiently large order. [Ties](ShapeTies.lean) then have zero weighted mass at every threshold.

**Rate and center.** A second estimate, `uniform_seven`, gives $|R_j^\diamond(s)-T(s)|\le C/j$ simultaneously for all real $s$ at every sufficiently large $j$. The [log ratio](ShapeLogRatio.lean) differs from $-x$ by at most $C_1/j$, and the [density error](ShapeDensity.lean) is at most $C_2/j$. The two tests can differ only [within $C_1/j$ of $-s$](ShapeStrip.lean). [Integrating](ShapeComparison.lean) and [dividing by the scaled jump](ShapeRate.lean) proves the bound.

At $s=0$ the decreasing weight retains the part below $1/j$. Its [unweighted share](ShapeLeft.lean) is $(j-1)/(2j)$. Across the contributing interval $|q-1/j|\le 2/j^2$. Subtracting $p'(1/j)$ leaves [an error of order $j^{-2}$](ShapeBias.lean) in that share. Thus $j(1/2-R_j^>(0))\to1/2$, so the uniform rate is sharp. For the quadratic chirp [the share is exact](ShapeCenter.lean) at every $j\ge3$.

**Sampled filters.** [quadratic_iterated](ShapeProcessors.lean) applies to the original quadratic taps with $0<\alpha<1$ and any sequence of direct terms. At tolerance $B_j e^s H^{-j/2}$, replace $F_j^\diamond$ above by the cut count, minimum memory with continuous prefix encoders or minimum stationary linear memory, each divided by $H$. [Take $H\to\infty$ first](ShapeIterated.lean) at fixed order, then $j\to\infty$. For general sweeps [Sweep.iterated](ShapeOperators.lean) assumes the two outer bounds in [equation (2)](../../preprints/chirp-memory/smooth.tex#L27) for the sampled filter. Establishing those bounds beyond the quadratic case remains open in Lean. The profile rate gives no error estimate when $j$ and $H$ grow together.

## How the checks fit together

Keep the written proof as the reference for the model, quantifiers and interpretation. Use Lean to check the general deductions and inspect the hypotheses of each declaration. Use exact computations to reproduce finite claims and catch implementation mistakes. Floating-point experiments can diagnose discrepancies, but cannot certify a strict inequality near equality.

For the [periodic processor](../../preprints/hankel-dilations/METHODS.md), compare the sample emitted at each time with the ordered queue, including startup, wraparound and the delayed tail. The replay covers a full address period. Lean proves the output identity at every time. For the chirp, the integer certificate bounds memory at a specified horizon. The Lean theorem describes the limiting fractions for all three quantities. If results disagree, check the horizon, units, threshold convention and processor class before changing a claim.

## Tool and computational resource disclosure

OpenAI Codex wrote and tested these modules using Lean and Mathlib 4.31.0 on Apple Silicon. The proofs use the project’s pinned dependencies. Cost and energy are unknown. Human review remains pending.
