import ReturnData

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast
open Rect Expansion

def upperCost (M : ℝ) := (M*M+(1+M)*(4*M))*M
def lowerCost (M : ℝ) := (M*M+M*(6*M))*(2*M)
def tailCost (M : ℝ) := M*M*(4*M)
def shortCost (M : ℝ) := M*(1+M)*M^2*(2*M)

namespace ReturnData
variable {I O : Finset ℤ} {n k : ℕ} {α v B M e : ℝ} {g d c : ℂ}
  (r : ReturnData I O n k α v B M e g d c)
include r

lemma tilt_bound : tilt d (stepSize k e c) ≤ 4*M*e := by
  unfold tilt
  linarith [r.z_small,r.d_small]

lemma row_cost : rowCost O n g d (stepSize k e c) ≤ upperCost M * e^(k+2) := by
  have hp := r.mp
  have ep := r.ep
  have t := tilt_pos d (stepSize k e c)
  have a := mul_le_mul r.nn r.ratio (norm_nonneg _) hp.le
  have b := mul_le_mul (add_le_add_right r.no 1) r.tilt_bound t (by positivity)
  unfold rowCost
  exact (mul_le_mul (add_le_add a b) r.z_bound (norm_nonneg _) (by positivity)).trans_eq
    (by unfold upperCost; ring)

/-- Uniform upper estimate at the first non-strong direction. -/
theorem upper_weak (hk : k ≤ n) :
    (rectanglePath I O k g d (stepSize k e c)).singularValues n ≤
      ‖remnant n k g d (stepSize k e c)‖ + upperCost M * e^(k+2) :=
  (r.shape.corrected_upper r.gap r.toPoint.small hk).trans (add_le_add_right r.row_cost _)

lemma sum_pivot : ‖pivot n g d + stepSize k e c‖ ≤ 2*M*e := by
  have a := r.pivot_upper.trans (mul_le_mul_of_nonneg_left
    (power_bound r.ep.le r.rates.unit n) r.mp.le)
  exact (norm_add_le _ _).trans (by linarith [r.z_small])

/-- At resonance the full residual, including the return, is small at
the scale e^(n+1). This estimate is needed before bounding the loss. -/
lemma resonant_cost (hk : n = k) :
    testCost I n g d (stepSize k e c) * ‖pivot n g d + stepSize k e c‖ ≤
      lowerCost M * e^(k+2) := by
  subst k
  have hp := r.mp
  have ep := r.ep
  have a := mul_le_mul r.nn r.ratio (norm_nonneg _) hp.le
  have b : 2*(‖pivot n g d + stepSize n e c‖ + ‖d‖) ≤ 6*M*e :=
    by linarith [r.sum_pivot,r.d_small]
  have y := mul_le_mul r.ni b (by positivity) hp.le
  have u : ‖pivot n g d + stepSize n e c‖ ≤ 2*M*e^(n+1) :=
    (norm_add_le _ _).trans (by linarith [r.pivot_upper,r.z_bound])
  exact (mul_le_mul (add_le_add a y) u (norm_nonneg _) (by positivity)).trans_eq
    (by unfold lowerCost; ring)

end ReturnData

end Paths
end Chirp
#print axioms Chirp.Paths.ReturnData.upper_weak
#print axioms Chirp.Paths.ReturnData.resonant_cost
