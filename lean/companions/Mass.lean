import Paired
open scoped ContDiff
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Expansion

open Term

theorem compact_mass {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (a : Term)
    (N : ℕ) {K : Set ℝ} (hk : IsCompact K) {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w T : ℝ), 1 ≤ T → ∀ F : ℝ → ℂ,
      IntegrableOn F (Ioi 0) →
      (∀ x > 0, F x ≠ 0 → x ∈ K ∧ δ*T ≤ |p x-w| ∧ F x = (stages hp a N).val p x w) →
      (∫ x in Ioi (0:ℝ), ‖F x‖) ≤ C/T^N := by
  obtain ⟨M,hm,b⟩ := Term.uniform (p := p) (stages hp a N) hd K hk
  have ord : N ≤ (stages hp a N).order := by
    simpa [boundary,scalar,order] using order_boundary hp a N
  let μ := volume.restrict (Ioi (0:ℝ))
  refine ⟨μ.real K*M,by positivity,?_⟩
  intro w T ht F hi support
  have ht' : 0 < T := by linarith
  have hK : μ K ≠ ⊤ := ne_of_lt ((Measure.restrict_le_self (μ := volume) (s := Ioi 0) K).trans_lt
    hk.measure_lt_top)
  have ig : Integrable (K.indicator (fun _ => M/T^N)) μ :=
    (integrableOn_const hK).integrable_indicator hk.measurableSet
  have e : (∫ x, K.indicator (fun _ => M/T^N) x ∂μ) = μ.real K*M/T^N := by
    rw [integral_indicator hk.measurableSet,setIntegral_const,smul_eq_mul,mul_div_assoc]
  rw [← e]
  apply integral_mono_ae hi.norm ig
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  by_cases h : F x = 0
  · simp only [h,norm_zero]
    exact indicator_nonneg (fun _ _ => by positivity) _
  obtain ⟨m,g,q⟩ := support x hx h
  rw [indicator_of_mem m,q]
  exact weaken (b x m w T ht g) hm ht ord

def refAmp (a r : ℂ) (n : ℕ) (u : ℝ) := a*r^n*Real.exp (-u)

theorem exponential_mass (a r : ℂ) (n : ℕ) {T D : ℝ}
    (hr : ‖r‖ ≤ D/T) :
    (∫ u in Ioi (0:ℝ), ‖refAmp a r n u‖) ≤ ‖a‖*D^n/T^n := by
  simp only [refAmp,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  rw [integral_const_mul,integral_exp_neg_Ioi_zero,mul_one,mul_div_assoc,← div_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr _) (norm_nonneg _)

theorem reference_chain (a : ℂ) (H w : ℝ) (hw : w ≠ 0) (N : ℕ) :
    let q := -2*Real.pi*w
    let r := (Complex.I*q)⁻¹
    Chain H (fun x => H*q*x) (refAmp a r) (fun j => refAmp a r (j+1)) N := by
  intro q r
  have nz : Complex.I*q ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (by unfold q; exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hw))
  refine ⟨by simp,?_,?_,?_,?_⟩
  · intro j _
    exact ((integrableOn_exp_neg_Ioi 0).ofReal).const_mul _
  · intro x _
    refine ⟨q,by simpa using (hasDerivAt_id' x).const_mul (H*q),?_⟩
    intro j _
    unfold refAmp
    rw [pow_succ]
    unfold r
    have hq := right_ne_zero_of_mul nz
    field_simp
  · intro j _ x _
    have e := ((hasDerivAt_id' x).neg.exp.ofReal_comp).const_mul (a*r^(j+1))
    unfold refAmp
    simpa using e
  · intro j _
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [norm_mul,osc_norm,mul_one,refAmp,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (‖a‖*‖r^(j+1)‖)

end Expansion
end Chirp
#print axioms Chirp.Expansion.compact_mass
#print axioms Chirp.Expansion.exponential_mass
#print axioms Chirp.Expansion.reference_chain
