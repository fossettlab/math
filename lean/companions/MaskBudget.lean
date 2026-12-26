import MaskMargin

open MeasureTheory Set Filter Topology Module
open scoped ContDiff Classical
noncomputable section
namespace Chirp
namespace Correction
open Expansion Rect Paths Counts
variable {α b δ ν η v l u : ℝ} {k H : ℕ}

lemma log_small :
    Tendsto (fun H : ℕ => Real.log (5*(H:ℝ)) * eps H) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero
  have d := (eps_limit.const_mul (Real.log 5)).add (h.comp tendsto_natCast_atTop_atTop)
  rw [mul_zero,zero_add] at d
  apply d.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with H e
  simp only [Function.comp_apply,eps,Real.sqrt_eq_rpow,
    Real.log_mul (by norm_num : (5:ℝ) ≠ 0) (by positivity : (H:ℝ) ≠ 0)]
  ring

theorem price_small : Tendsto (fun H : ℕ => price (2*H)*eps H) atTop (𝓝 0) := by
  have r := log_small.const_mul (Real.exp 2 * (1/2))
  rw [mul_zero] at r
  apply squeeze_zero' _ _ r
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with H h
    exact mul_nonneg (price_bounds h).1 (eps_pos h).le
  filter_upwards [eventually_gt_atTop (0:ℕ)] with H h
  apply (mul_le_mul_of_nonneg_right (price_bounds h).2 (eps_pos h).le).trans
  exact le_of_eq (by ring)

/-- Even the paper's conversion factor on the cut error fits inside the
remaining margin. This is just the scalar inequality, independent of the
existence of a processor with that error. -/
theorem budget_room (hd : 0 < δ) (b C : ℝ) (k : ℕ) :
    ∀ᶠ H : ℕ in atTop, (b-δ/2)*eps H^(k+1) + price (2*H)*(C*eps H^(k+2)) <
      b*eps H^(k+1) := by
  have r := price_small.const_mul C
  rw [mul_zero] at r
  filter_upwards [eventually_gt_atTop (0:ℕ),r.eventually (gt_mem_nhds (half_pos hd))] with H h m
  change C*(price (2*H)*eps H) < δ/2 at m
  have t := mul_lt_mul_of_pos_right m (pow_pos (eps_pos h) (k+1))
  rw [pow_succ (eps H) (k+1)]
  linarith

end Correction
end Chirp
#print axioms Chirp.Correction.price_small
#print axioms Chirp.Correction.budget_room
