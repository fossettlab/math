import ReturnRates

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast
open Rect Expansion

namespace ReturnData
variable {I O : Finset ℤ} {n k : ℕ} {α v B M e : ℝ} {g d c : ℂ}
  (r : ReturnData I O n k α v B M e g d c)
include r

theorem late_tail (hk : k ≤ n) :
    (rectanglePath I O k g d (stepSize k e c)).singularValues (n+1) ≤
      tailCost M * e^(k+2) := by
  have hp := r.mp
  have ep := r.ep
  apply (r.shape.corrected_tail r.gap hk).trans
  have a := mul_le_mul r.no r.z_bound (norm_nonneg _) hp.le
  exact (mul_le_mul a r.tilt_bound (tilt_pos _ _) (by positivity)).trans_eq
    (by unfold tailCost; ring)

/-- For m < j the inverse loses m powers but two returns supply 2j.
In particular the estimate includes the borderline m = j-1. -/
theorem early_tail (hk : n < k) :
    (rectanglePath I O k g d (stepSize k e c)).singularValues (n+1) ≤
      shortCost M * e^(k+2) := by
  have hp := r.mp
  have ep := r.ep
  have pp : 0 < ‖pivot n g d‖ := by
    have p := lt_of_lt_of_le (by positivity : 0 < e^(n+1)) r.pivot_lower
    exact pos_of_mul_pos_right p (by positivity)
  have live (w : stepSize k e c ≠ 0) : k ≤ n+1 :=
    r.live (fun f => w (by simp [stepSize,f]))
  apply (r.shape.short_tail r.toPoint.nz r.toPoint.small pp live).trans
  rw [div_le_iff₀ pp]
  have a := mul_le_mul r.no (add_le_add_right r.nn 1) (by positivity) hp.le
  have b : (e^(k+1))^2 ≤ e^(k+2)*e^(n+1) := by
    rw [← pow_mul,← pow_add]
    exact pow_le_pow_of_le_one ep.le r.rates.unit (by omega)
  have z := pow_le_pow_left₀ (norm_nonneg _) r.z_bound 2
  rw [mul_pow] at z
  have t := b.trans (mul_le_mul_of_nonneg_left r.pivot_lower (by positivity))
  exact (mul_le_mul a (z.trans (mul_le_mul_of_nonneg_left t (by positivity)))
    (by positivity) (by positivity)).trans_eq (by unfold shortCost; ring)

theorem late_weak (hk : k < n) :
    (rectanglePath I O k g d (stepSize k e c)).singularValues n ≤
      (M+upperCost M) * e^(k+2) := by
  have a := r.upper_weak hk.le
  rw [remnant,if_neg hk.ne',add_zero] at a
  rw [add_mul]
  exact a.trans (add_le_add_left (r.pivot_upper.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one r.ep.le r.rates.unit (by omega)) r.mp.le)) _)

theorem early_weak (hk : n < k) :
    |(rectanglePath I O k g d (stepSize k e c)).singularValues n -
      e^(n+1) * W α n v| ≤ (M+M)*e^(n+2) := by
  have a := (return_change I O k g d (stepSize k e c) n).trans (r.z_bound.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one r.ep.le r.rates.unit
      (by omega : n+2 ≤ k+1)) r.mp.le))
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add a (r.sharp_data.relaxed r.ep r.rates.unit r.mp))

end ReturnData

end Paths
end Chirp
#print axioms Chirp.Paths.ReturnData.late_tail
#print axioms Chirp.Paths.ReturnData.early_tail
#print axioms Chirp.Paths.ReturnData.late_weak
#print axioms Chirp.Paths.ReturnData.early_weak
