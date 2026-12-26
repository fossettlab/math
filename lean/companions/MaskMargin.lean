import MaskGain
import Mathlib.Analysis.SpecialFunctions.Artanh

open MeasureTheory Set Filter Topology Module
open scoped ContDiff Classical
noncomputable section
namespace Chirp
namespace Correction
open Expansion Rect Paths Counts
open Real

/-- The scalar factor in the next lemma of Section 4, for a filter
through lag M. This definition makes no realization assumption. -/
def damping (M : ℕ) := exp (-(1/(M:ℝ)))
def price (M : ℕ) := (damping M ^ (2*M))⁻¹ * artanh (damping M)

variable {M H : ℕ}

theorem damping_range (h : 0 < M) : damping M ∈ Ioo (0:ℝ) 1 :=
  ⟨exp_pos _,exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))⟩

theorem amplification (h : 0 < M) : (damping M ^ (2*M))⁻¹ = exp 2 := by
  rw [damping,← exp_nat_mul,← Real.exp_neg]
  congr 1
  push_cast
  field_simp

lemma damping_ratio (h : 0 < M) :
    (1+damping M)/(1-damping M) ≤ 1+2*(M:ℝ) := by
  have u := damping_range h
  have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/(M:ℝ))) u.1.le
  have r : damping M * exp (1/(M:ℝ)) = 1 := by
    rw [damping,← Real.exp_add,neg_add_cancel,Real.exp_zero]
  rw [r,mul_add,← mul_div_assoc,mul_one] at e
  have p := (div_le_iff₀ (by positivity : (0:ℝ) < M)).mp (le_sub_iff_add_le.mpr e)
  apply (div_le_iff₀ (sub_pos.mpr u.2)).mpr
  linarith

theorem price_bounds (h : 0 < H) :
    0 ≤ price (2*H) ∧ price (2*H) ≤ exp 2 * (1/2 * log (5*(H:ℝ))) := by
  have m : 0 < 2*H := by omega
  obtain ⟨a,b⟩ := damping_range m
  rw [price,amplification m,artanh_eq_half_log ⟨by linarith,b.le⟩]
  have q := sub_pos.mpr b
  constructor
  · have r : 1 ≤ (1+damping (2*H))/(1-damping (2*H)) :=
      (one_le_div q).mpr (by linarith)
    have := Real.log_nonneg r
    positivity
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.log_le_log (div_pos (by linarith) q)
  apply (damping_ratio m).trans
  push_cast
  linarith [show (1:ℝ) ≤ H by exact_mod_cast h]

end Correction
end Chirp
#print axioms Chirp.Correction.damping_range
#print axioms Chirp.Correction.amplification
#print axioms Chirp.Correction.damping_ratio
#print axioms Chirp.Correction.price_bounds
