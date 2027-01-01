import ReturnRows

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast

/-- The unscaled residual for the actual coefficients, before taking
their leading approximations. Only k = n contributes a direct return. -/
def remnant (n k : ℕ) (g d z : ℂ) := pivot n g d + if n = k then z else 0

def rowCost (O : Finset ℤ) (n : ℕ) (g d z : ℂ) :=
  (n*‖-d/g‖ + (1+O.card:ℝ)*tilt d z)*‖z‖

namespace Shape
variable {I O : Finset ℤ} {n k : ℕ} {g d z : ℂ} (S : Shape I O n) {x : Coeff I}
include S

theorem first_row (h : Quiet n (rectanglePath I O k g d z) x)
    (gap : 0 < n → 1/2 ≤ ‖g‖) (hd : ‖-d/g‖ ≤ 1) (hk : k ≤ n) :
    ‖val (rectanglePath I O k g d z x) 0 - remnant n k g d z * val x n‖ ≤
      (n*‖-d/g‖+tilt d z)*‖z‖*‖x‖ := by
  have hg (p : 0 < n) : g ≠ 0 := norm_pos_iff.mp (by linarith [gap p])
  have a := S.first_error h hg hd
  rw [val_row _ _ _ _ _ (S.output 0 le_rfl (by omega)),zero_sub,S.before x (by omega),
    mul_zero,zero_add,zero_add,remnant,add_mul,add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add a (d := ‖z‖ * (tilt d z * ‖x‖)) ?_).trans_eq (by ring))
  by_cases e : n = k
  · subst k
    rw [if_pos rfl,sub_self,norm_zero]
    exact mul_nonneg (norm_nonneg _) (mul_nonneg (tilt_pos _ _) (norm_nonneg _))
  rw [if_neg e,zero_mul,sub_zero,norm_mul]
  exact mul_le_mul_of_nonneg_left (S.early h gap (by omega)) (norm_nonneg _)

/-- A rank n test keeping the signed residual and both exterior errors. -/
theorem corrected_upper (gap : 0 < n → 1/2 ≤ ‖g‖) (hd : ‖-d/g‖ ≤ 1) (hk : k ≤ n) :
    (rectanglePath I O k g d z).singularValues n ≤
      ‖remnant n k g d z‖ + rowCost O n g d z := by
  have tp := tilt_pos d z
  apply upper_rows _ 1 n (by unfold rowCost; positivity)
  intro x h
  have m := S.output 0 le_rfl (by omega)
  have a := S.first_row h gap hd hk
  have b := (norm_le_norm_sub_add _ _).trans (add_le_add a
    (show ‖remnant n k g d z * val x n‖ ≤ ‖remnant n k g d z‖*‖x‖ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (val_bound _ _) (norm_nonneg _)))
  have p : 0 ≤ ‖z‖ * (tilt d z * ‖x‖) := by positivity
  refine (distinguished _ m p b ?_).trans_eq (by unfold rowCost; ring)
  intro i ne
  rcases lt_or_gt_of_ne ne with l|l
  · exact S.outside h gap hk i l
  have := S.last _ i.property
  have e := h i.val (by omega) (by omega)
  rw [get _ i.property] at e
  rw [e,norm_zero]
  exact p

/-- Spending one more row removes the residual even without cancellation. -/
theorem corrected_tail (gap : 0 < n → 1/2 ≤ ‖g‖) (hk : k ≤ n) :
    (rectanglePath I O k g d z).singularValues (n+1) ≤ O.card * ‖z‖ * tilt d z := by
  have tp := tilt_pos d z
  apply upper_rows _ 0 (n+1) (by positivity)
  intro x h
  refine (bound_coords _ (B := ‖z‖ * (tilt d z * ‖x‖)) ?_).trans_eq (by ring)
  intro i
  by_cases l : i.val < 0
  · exact S.outside (fun _ p q => h _ (by omega) (by omega)) gap hk i l
  have := S.last _ i.property
  have e := h i.val (by omega) (by omega)
  rw [get _ i.property] at e
  rw [e,norm_zero]; positivity

end Shape

end Paths
end Chirp
#print axioms Chirp.Paths.Shape.first_row
#print axioms Chirp.Paths.Shape.corrected_upper
#print axioms Chirp.Paths.Shape.corrected_tail
