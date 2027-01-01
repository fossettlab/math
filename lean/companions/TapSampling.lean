import TapChain
import SampledSymbol

open scoped ContDiff
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Expansion

open Term
open Asymptotics
variable {a : ℝ → ℂ} {p f : ℝ → ℝ} {H R δ v : ℝ}

theorem tap_summable (cut : ∀ x > R, a x = 0) (hh : 0 < H) (f : ℝ → ℝ) (v : ℝ) :
    Summable (sample a f H v) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (R*H)
  apply summable_of_ne_finset_zero (s := Finset.range m)
  intro n hn
  have e : (m:ℝ) ≤ n := by exact_mod_cast (not_lt.mp (mt Finset.mem_range.mpr hn))
  simp [sample,cut _ ((lt_div_iff₀ hh).mpr (hm.trans_le e))]

/-- The decay here is for Poisson at fixed H. Its constant does not enter
the uniform expansion. Only the exponential survives on the right tail. -/
theorem paired_mesh (cut : ∀ x > R, a x = 0) (h0 : f 0 = 0) (hh : 0 < H) (v : ℝ) :
    IsBigO (cocompact ℝ) (mesh H (difference a f H v)) (fun x : ℝ => |x|^(-(2:ℝ))) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    ((Real.isLittleO_pow_exp_atTop (n := 2)).def (by norm_num : (0:ℝ) < 1))
  apply IsBigO.of_bound (‖a 0‖ * H^2)
  filter_upwards [(isCompact_Icc (a := (0:ℝ)) (b := max R m * H)).compl_mem_cocompact] with x hx
  rcases le_or_gt x 0 with h | h
  · rw [mesh,left_zero _ _ h0 _ (div_nonpos_of_nonpos_of_nonneg h hh.le),norm_zero]
    positivity
  have big : max R m < x/H := (lt_div_iff₀ hh).mpr
    (lt_of_not_ge fun h' => hx (mem_Icc.mpr ⟨h.le,h'⟩))
  have y : 0 < x/H := by positivity
  have e : (x/H)^2 ≤ Real.exp (x/H) := by
    simpa only [one_mul, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Real.exp_pos _).le] using hm _ ((max_lt_iff.mp big).2.le)
  have b : Real.exp (-(x/H)) ≤ ((x/H)^2)⁻¹ := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) e
  simp only [mesh,difference,max_eq_left y.le,cut _ ((max_lt_iff.mp big).1),zero_mul,zero_sub,
    norm_neg,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,osc_norm,
    mul_one,abs_of_pos h,Real.rpow_neg h.le,Real.rpow_two,Real.norm_of_nonneg (by positivity : 0 ≤ (x^2)⁻¹)]
  apply (mul_le_mul_of_nonneg_left b (norm_nonneg (a 0))).trans_eq
  rw [div_pow,inv_div]
  ring

/-- The same gap controls all integer translates, including -1. -/
theorem translate_gap {d : ℝ} (hd : 0 < δ) (lo : δ ≤ d) (hi : d ≤ 1-δ) (z : ℤ) :
    δ/2 * weight z ≤ |d+z| := by
  unfold weight
  rcases le_or_gt 0 z with h | h
  · have hz : (0:ℝ) ≤ z := by exact_mod_cast h
    rw [abs_of_nonneg hz,abs_of_nonneg (by linarith : (0:ℝ) ≤ d+z)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1-δ) hz]
  have hz : (z:ℝ) ≤ -1 := by exact_mod_cast (by omega : z ≤ -1)
  rw [abs_of_neg (by linarith : (z:ℝ) < 0),abs_of_neg (by linarith : d+z < 0)]
  nlinarith [mul_nonneg (by linarith : 0 ≤ 2-δ) (by linarith : 0 ≤ -(z:ℝ)-1)]

lemma tone_ne_one (hw : ∀ z : ℤ, v+z ≠ 0) : tone v ≠ 1 := by
  intro h
  obtain ⟨z,hz⟩ := Complex.exp_eq_one_iff.mp h
  apply hw z
  have e : ((v:ℂ)+z) * (2 * Real.pi * Complex.I) = 0 := by
    push_cast at hz
    linear_combination -hz
  have pi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact_mod_cast ((mul_eq_zero.mp e).resolve_right
    (mul_ne_zero (mul_ne_zero (by norm_num) pi) Complex.I_ne_zero))

lemma osc_mul (u t : ℝ) : oscillation (u+t) = oscillation u * oscillation t := by
  rw [oscillation,Complex.ofReal_add,mul_add,Complex.exp_add]
  rfl

/-- Split only within a single alias. The boundary terms at order zero
still have to cancel before any absolute summation over z. -/
theorem alias_split (ha : IntegrableOn a (Ioi 0)) (hf : Continuous f)
    (H v : ℝ) (z : ℤ) :
    aliasIntegral H (difference a f H v) z =
      half (aliasPhase H f (v+z)) a -
      half (fun x => H*(-2*Real.pi*(v+z))*x) (refProfile (a 0)) := by
  have ia : IntegrableOn (refProfile (a 0)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).ofReal.const_mul _
  have ic : Continuous (aliasPhase H f (v+z)) := by unfold aliasPhase; fun_prop
  unfold half aliasIntegral
  rw [← integral_sub (half_int ha ic.continuousOn) (half_int ia (by fun_prop))]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only [difference,max_eq_left (mem_Ioi.mp hx).le,aliasPhase,refProfile]
  rw [show 2*Real.pi*H*(f x-(v+z)*x) =
    -2*Real.pi*H*x*z + 2*Real.pi*(H*f x-H*x*v) by ring,
    show H*(-2*Real.pi*(v+z))*x = -2*Real.pi*H*x*z + -2*Real.pi*H*x*v by ring,
    osc_mul,osc_mul]
  ring

lemma tap_split (hp : ContDiff ℝ ∞ p) (ha : ContDiff ℝ ∞ a)
    (hf : ∀ x : ℝ, HasDerivAt f (p x) x) (h0 : f 0 = 0) (p0 : p 0 = 0)
    (hR : 0 ≤ R) (cut : ∀ x > R, a x = 0)
    (H v : ℝ) (N : ℕ) (gap : ∀ z : ℤ, ∀ x ∈ Icc 0 R, p x ≠ v+z)
    (hw : ∀ z : ℤ, v+z ≠ 0) (z : ℤ) :
    aliasIntegral H (difference a f H v) z =
      (tapSide hp ha hf h0 p0 hR cut H v N gap).main z -
      (referenceSide H v N (a 0) hw).main z := by
  rw [alias_split (compact_half_integrable ha.continuous.continuousOn cut)
    (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt)]
  have e : refAmp (a 0) (ratio (v+z)) 0 = refProfile (a 0) := by
    funext x
    simp [refAmp,refProfile]
  change _ = half (aliasPhase H f (v+z)) a -
    half (fun x => H*(-2*Real.pi*(v+z))*x) (refAmp (a 0) (ratio (v+z)) 0)
  rw [e]

end Expansion
end Chirp
#print axioms Chirp.Expansion.tap_summable
#print axioms Chirp.Expansion.paired_mesh
#print axioms Chirp.Expansion.translate_gap
#print axioms Chirp.Expansion.alias_split
