import Packets
open MeasureTheory AddCircle Set Module
open scoped InnerProductSpace ContDiff
noncomputable section
namespace Chirp
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

variable {N : ℕ} [NeZero N] {J : Finset (ZMod N)} {Φ : UnitCircle → ℝ}

lemma series_sum (d : C(UnitCircle,ℂ)) (hb : Summable fun l => ‖fourierCoeff d l‖)
    (c : ℤ → ℂ) (S : Finset ℤ) :
    inverseSeries (∑ s ∈ S, c s • column (fourierCoeff d) s) =ᵐ[haarAddCircle]
      fun z => d z * inverseSeries (∑ s ∈ S, c s • impulse s) z := by
  unfold inverseSeries
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty,map_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 haarAddCircle] with z hz
    simp
  | @insert s S hs ih =>
    rw [Finset.sum_insert hs,Finset.sum_insert hs,map_add,map_add,map_smul,map_smul]
    let u := inverseSeries (column (fourierCoeff d) s)
    let v := inverseSeries (impulse s)
    let w := inverseSeries (∑ i ∈ S, c i • column (fourierCoeff d) i)
    let y := inverseSeries (∑ i ∈ S, c i • impulse i)
    have hv : v =ᵐ[haarAddCircle] ⇑(fourier s) := by
      unfold v inverseSeries impulse
      rw [HilbertBasis.repr_symm_single,coe_fourierBasis]
      exact coeFn_fourierLp 2 s
    filter_upwards [ih,column_series d hb s,hv,Lp.coeFn_add (c s • u) w,
      Lp.coeFn_add (c s • v) y,Lp.coeFn_smul (c s) u,Lp.coeFn_smul (c s) v]
      with z h i j k l m n
    change (c s • u + w) z = d z * (c s • v + y) z
    change w z = d z * y z at h
    change u z = _ at i
    rw [k,l,Pi.add_apply,Pi.add_apply,m,n,Pi.smul_apply,Pi.smul_apply,h,i,j]
    simp only [smul_eq_mul]
    ring

theorem commute_packet (hm : Measurable Φ) (H : ℝ) (l a : ℤ)
    (d : C(UnitCircle,ℂ)) (hb : Summable fun l => ‖fourierCoeff d l‖) (x : Amplitudes J) :
    inverseSeries (transport hm H l (convPacket a (fourierCoeff d) x)) =ᵐ[haarAddCircle]
      fun z => d z * inverseSeries (transport hm H l (synth a 0 x)) z := by
  have h := series_sum d hb (synth a 0 x) (Finset.Ico a (a+N))
  have e := shifted a 0 x
  simp only [add_zero] at e
  rw [← e,← conv_columns a _ hb x] at h
  filter_upwards [h,transport_symbol hm H l (convPacket a (fourierCoeff d) x),
    transport_symbol hm H l (synth a 0 x)] with z i j k
  rw [j,k,i,mul_left_comm]

theorem slow_factor (hm : Measurable Φ) (H : ℝ) (hh : 1 ≤ H) (l a : ℤ)
    (d : C(UnitCircle,ℂ)) {p : ℕ} (hp : 0 < p) {C : ℝ} (hc : 0 ≤ C)
    (hs : ContDiff ℝ ∞ (fun t : ℝ => d t))
    (h0 : (fun t : ℝ => d t) =ᶠ[nhds 0] 0) (h1 : (fun t : ℝ => d t) =ᶠ[nhds 1] 0)
    (bound : ∀ t ∈ uIoc (0:ℝ) 1, ‖iteratedDeriv (2*p+1) (fun z : ℝ => d z) t‖ ≤ C)
    (J : Finset (ZMod N)) :
    ∃ R : Amplitudes J →ₗ[ℂ] (ℤ → ℂ), (finrank ℂ R.range : ℝ) ≤ 4*(Real.sqrt H+1) ∧
      ∀ x, R x = 0 → ∀ y : Lattice,
      (inverseSeries y =ᵐ[haarAddCircle] fun z =>
        d z * inverseSeries (transport hm H l (synth a 0 x)) z) →
      ∀ S : Set ℤ, ‖timeMask S (y - transport hm H l (synth a 0 (sampleDiag d x)))‖ ≤
        (8*2^(2*p+1)*C)/H^p * ‖x‖ := by
  obtain ⟨_,_,jet⟩ := cutoff_jet hs h0 h1 (2*p+1)
  have j : Jet (2*p+1) C (fun k => iteratedDeriv k (fun t : ℝ => d t)) :=
    ⟨jet.diff,jet.integ,jet.periodic,bound⟩
  have hH : 0 < H := by linarith
  let K := ⌈Real.sqrt H⌉₊
  have hk : 0 < K := by unfold K; positivity
  have hs' : H ≤ (K:ℝ)^2 := (Real.sq_sqrt hH.le).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil _) _)
  obtain ⟨R,r,e⟩ := smooth_factor a d (by omega) hk hc j iteratedDeriv_zero J
  refine ⟨R,?_,?_⟩
  · have h' : (finrank ℂ R.range : ℝ) ≤ 4*(K:ℝ) := by exact_mod_cast r
    unfold K at h'
    linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg H)]
  intro x hx y hy S
  have t := smooth_tail (by omega) hk hc j
  rw [iteratedDeriv_zero,coeff_eq] at t
  have eq : y = transport hm H l (convPacket a (fourierCoeff d) x) :=
    fourierBasis.repr.symm.injective (Lp.ext (hy.trans
      (commute_packet hm H l a d (restore t.1) x).symm))
  rw [eq,← map_sub]
  apply (mask_norm _ _).trans
  rw [LinearIsometry.norm_map]
  exact (e x hx).trans (mul_le_mul_of_nonneg_right (GroupData.rate hh hc hs' p) (norm_nonneg _))

end Chirp
#print axioms Chirp.commute_packet
#print axioms Chirp.slow_factor
