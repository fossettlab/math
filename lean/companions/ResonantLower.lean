import ReturnUpper

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast

/-- Loss in testing the resonant path on inputs supported on the
common positions. This remains finite if the leading residual cancels. -/
def testCost (I : Finset ℤ) (n : ℕ) (g d z : ℂ) :=
  (n:ℝ)*‖-d/g‖ + I.card * (2*(‖pivot n g d + z‖ + ‖d‖))

namespace Shape
variable {I O : Finset ℤ} {n k : ℕ} {g d z : ℂ} (S : Shape I O n) {x : Coeff I}
include S

variable (supp : ∀ i : I, (n:ℤ) < i.val → x i = 0)
include supp

lemma resonant_rows (g d z : ℂ) {a : ℤ} (l : 0 ≤ a) (u : a < n) :
    val (rectanglePath I O n g d z x) (a+1) = g * val x a + d * val x (a+1) := by
  have v : val x (a+1+n) = 0 := by
    by_cases b : a+1+(n:ℤ) ∈ I
    · rw [get _ b]; exact supp _ (by dsimp; omega)
    exact off _ b
  rw [val_row _ _ _ _ _ (S.output _ (by omega) (by omega)),
    add_sub_cancel_right,v,mul_zero,add_zero]

theorem resonant_top (z : ℂ) (hg : 0 < n → g ≠ 0) (hd : ‖-d/g‖ ≤ 1) :
    ‖pivot n g d + z‖ * ‖val x n‖ ≤
      (1+n*‖-d/g‖)*‖rectanglePath I O n g d z x‖ := by
  let y := rectanglePath I O n g d z x
  have h (a : ℕ) (b : a < n) : ‖g * val x a + d * val x ((a:ℤ)+1)‖ ≤ ‖y‖ := by
    rw [← S.resonant_rows supp g d z (by omega) (by omega)]
    exact val_bound _ _
  have t := telescope x h hg hd
  have u := val_bound y 0
  dsimp [y] at u
  rw [val_row _ _ _ _ _ (S.output 0 le_rfl (by omega)),zero_sub,S.before _ (by omega),
    zero_add,mul_zero,zero_add] at u
  rw [← norm_mul,add_mul]
  refine (norm_le_norm_sub_add _ (d * val x 0 + z * val x n)).trans ?_
  rw [add_sub_add_right_eq_sub,norm_sub_rev]
  exact (add_le_add t u).trans_eq (by unfold y; ring)

theorem resonant_test (z : ℂ) (gap : 0 < n → 1/2 ≤ ‖g‖) (hd : ‖-d/g‖ ≤ 1) :
    (‖pivot n g d + z‖-testCost I n g d z * ‖pivot n g d + z‖)*‖x‖ ≤
      ‖rectanglePath I O n g d z x‖ := by
  let R := ‖pivot n g d + z‖
  let y := rectanglePath I O n g d z x
  have rp : 0 ≤ R := norm_nonneg _
  have cp : 0 ≤ testCost I n g d z := by unfold testCost; positivity
  change (R-_ * R)*‖x‖ ≤ ‖y‖
  by_cases e : R * ‖x‖ ≤ ‖y‖
  · exact (mul_le_mul_of_nonneg_right (sub_le_self _ (mul_nonneg cp rp)) (norm_nonneg _)).trans e
  have m := S.input n (by omega) le_rfl
  have a : ‖x‖ ≤ ‖val x n‖ + I.card*(2*(R+‖d‖)*‖x‖) := by
    apply distinguished x m (by positivity) le_rfl
    intro i ne
    rcases lt_or_gt_of_ne ne with l|l
    · have b := S.nonneg _ i.property
      have w := norm_le_norm_sub_add (g * val x i.val) (-(d*val x (i.val+1)))
      rw [sub_neg_eq_add,← S.resonant_rows supp g d z b l,norm_neg,norm_mul,norm_mul,
        get x i.property] at w
      have p := mul_le_mul_of_nonneg_right (gap (by omega)) (norm_nonneg (x i))
      change ‖g‖ * ‖x i‖ ≤ ‖val y (i.val+1)‖ + _ at w
      linarith [val_bound y (i.val+1),
        mul_le_mul_of_nonneg_left (val_bound x (i.val+1)) (norm_nonneg d)]
    rw [supp _ l,norm_zero]; positivity
  have t : R*‖val x n‖ ≤ (1+n*‖-d/g‖)*‖y‖ :=
    S.resonant_top supp z (fun h => norm_pos_iff.mp (by linarith [gap h])) hd
  have d0 := mul_le_mul_of_nonneg_left (not_le.mp e).le
    (by positivity : 0 ≤ (n:ℝ)*‖-d/g‖)
  change (R - ((n:ℝ)*‖-d/g‖ + I.card * (2*(R+‖d‖)))*R)*‖x‖ ≤ ‖y‖
  linarith [mul_le_mul_of_nonneg_left a rp]

omit supp in
theorem resonant_lower (gap : 0 < n → 1/2 ≤ ‖g‖) (hd : ‖-d/g‖ ≤ 1) :
    ‖pivot n g d + z‖ - testCost I n g d z * ‖pivot n g d + z‖ ≤
      (rectanglePath I O n g d z).singularValues n := by
  apply lower _ (stepMap (segment (n+1)) I 0) (S.place le_rfl) (by rw [seg_dim]; omega)
  intro y
  apply S.resonant_test _ z gap hd
  intro i b
  rw [step_coord,sub_zero]
  exact off _ (by rw [mem_seg]; omega)

end Shape

end Paths
end Chirp
#print axioms Chirp.Paths.Shape.resonant_top
#print axioms Chirp.Paths.Shape.resonant_lower
