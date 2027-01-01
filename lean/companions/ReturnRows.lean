import PathSharp

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast

/-- On the kernel of the positive common rows there are n constraints.
No condition is placed on the exterior input coordinates. -/
def Quiet {I O : Finset ℤ} (n : ℕ) (A : Coeff I →ₗ[ℂ] Coeff O) (x : Coeff I) :=
  ∀ i : ℤ, 1 ≤ i → i < 1+n → val (A x) i = 0

def tilt (d z : ℂ) : ℝ := 2*(‖d‖+‖z‖)
lemma tilt_pos (d z : ℂ) : 0 ≤ tilt d z := by unfold tilt; positivity

namespace Shape
variable {I O : Finset ℤ} {n k : ℕ} {g d z : ℂ} (S : Shape I O n) {x : Coeff I}
include S

lemma forcing (h : Quiet n (rectanglePath I O k g d z) x) {a : ℤ} (l : 0 ≤ a) (u : a < n) :
    g * val x a + d * val x (a+1) = -(z * val x (a+1+k)) := by
  have t := h (a+1) (by omega) (by omega)
  rw [val_row _ _ _ _ _ (S.output _ (by omega) (by omega)),add_sub_cancel_right] at t
  exact eq_neg_of_add_eq_zero_left t

/-- The early inputs are small even when they receive a return from
a completely unconstrained exterior column. -/
theorem early (h : Quiet n (rectanglePath I O k g d z) x)
    (gap : 0 < n → 1/2 ≤ ‖g‖) {a : ℤ} (u : a < n) :
    ‖val x a‖ ≤ tilt d z * ‖x‖ := by
  by_cases l : 0 ≤ a
  · have e := S.forcing h l u
    have b := norm_le_norm_sub_add (g * val x a) (-(d * val x (a+1)))
    rw [sub_neg_eq_add,e,norm_neg,norm_neg,norm_mul,norm_mul,norm_mul] at b
    have m := mul_le_mul_of_nonneg_right (gap (by omega)) (norm_nonneg (val x a))
    unfold tilt
    linarith [mul_le_mul_of_nonneg_left (val_bound x (a+1)) (norm_nonneg d),
      mul_le_mul_of_nonneg_left (val_bound x (a+1+k)) (norm_nonneg z)]
  rw [S.before x (not_le.mp l),norm_zero]
  exact mul_nonneg (tilt_pos _ _) (norm_nonneg _)

theorem first_error (h : Quiet n (rectanglePath I O k g d z) x)
    (hg : 0 < n → g ≠ 0) (hd : ‖-d/g‖ ≤ 1) :
    ‖d * val x 0 - pivot n g d * val x n‖ ≤ n*‖-d/g‖*(‖z‖*‖x‖) := by
  apply telescope x _ hg hd
  intro i lt
  rw [S.forcing h (by omega) (by omega),norm_neg,norm_mul]
  exact mul_le_mul_of_nonneg_left (val_bound _ _) (norm_nonneg _)

/-- With k ≤ n a negative output row can only use an early input. -/
theorem outside (h : Quiet n (rectanglePath I O k g d z) x)
    (gap : 0 < n → 1/2 ≤ ‖g‖) (hk : k ≤ n) (i : O) (l : i.val < 0) :
    ‖rectanglePath I O k g d z x i‖ ≤ ‖z‖ * (tilt d z * ‖x‖) := by
  rw [S.negative x k g d z i l,norm_mul]
  exact mul_le_mul_of_nonneg_left (S.early h gap (by omega)) (norm_nonneg _)

end Shape

end Paths
end Chirp
#print axioms Chirp.Paths.Shape.early
#print axioms Chirp.Paths.Shape.first_error
#print axioms Chirp.Paths.Shape.outside
