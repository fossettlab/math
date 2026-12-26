import ReturnUpper

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast

namespace Shape
variable {I O : Finset ℤ} {n k : ℕ} {g d z : ℂ} (S : Shape I O n) {x : Coeff I}
include S

/-- If the common rows vanish, the sharp bidiagonal block on the
common inputs is forced by at most the norm of the return. -/
theorem common_kernel
    (h : ∀ i : ℤ, 0 ≤ i → i < 0+(↑(n+1 : ℕ):ℤ) → val (rectanglePath I O k g d z x) i = 0)
    (hg : 0 < n → g ≠ 0) (hd : ‖-d/g‖ ≤ 1) {a : ℤ} (u : a ≤ n) :
    ‖pivot n g d‖ * ‖val x a‖ ≤ (1+n:ℝ)*(‖z‖*‖x‖) := by
  by_cases p : 0 ≤ a
  · have f (i : ℕ) (b : i ≤ n) :
        ‖g * val x ((i:ℤ)-1) + d * val x i‖ ≤ ‖z‖*‖x‖ := by
      have t := h i (by omega) (by omega)
      rw [val_row _ _ _ _ _ (S.output _ (by omega) (by omega))] at t
      rw [eq_neg_of_add_eq_zero_left t,norm_neg,norm_mul]
      exact mul_le_mul_of_nonneg_left (val_bound _ _) (norm_nonneg _)
    have b : a.toNat ≤ n := by omega
    have w := S.common_bound x f hg hd a.toNat b
    rw [Int.toNat_of_nonneg p,norm_mul] at w
    apply w.trans
    apply (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hd)).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact add_le_add_right ((mul_le_of_le_one_right (Nat.cast_nonneg _) hd).trans
      (by exact_mod_cast b)) _
  rw [S.before _ (not_le.mp p),norm_zero,mul_zero]; positivity

/-- The two factors of z come from opposite exterior couplings.
For a short path the support test implies k ≤ n+1 whenever z is live. -/
theorem short_tail (hg : 0 < n → g ≠ 0) (hd : ‖-d/g‖ ≤ 1)
    (hp : 0 < ‖pivot n g d‖) (support : z ≠ 0 → k ≤ n+1) :
    (rectanglePath I O k g d z).singularValues (n+1) ≤
      O.card * (1+n:ℝ) * ‖z‖^2 / ‖pivot n g d‖ := by
  apply upper_rows _ 0 (n+1) (by positivity)
  intro x h
  have ub : 0 ≤ (1+n:ℝ) * ‖z‖^2 * ‖x‖ / ‖pivot n g d‖ := by positivity
  refine (bound_coords _ (B := (1+n:ℝ) * ‖z‖^2 * ‖x‖ / ‖pivot n g d‖) ?_).trans_eq
    (by ring)
  intro i
  by_cases l : i.val < 0
  · rw [S.negative x k g d z i l]
    by_cases m : z = 0
    · rw [m,zero_mul,norm_zero]; positivity
    have b := support m
    have f := S.common_kernel h hg hd (a := i.val+k) (by omega)
    rw [norm_mul,le_div_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left f (norm_nonneg z)]
  have := S.last _ i.property
  have e := h i.val (by omega) (by omega)
  rw [get _ i.property] at e
  rw [e,norm_zero]
  exact ub

end Shape

end Paths
end Chirp
#print axioms Chirp.Paths.Shape.common_kernel
#print axioms Chirp.Paths.Shape.short_tail
