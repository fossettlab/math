import PathPivot

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast

namespace Shape
variable {I O : Finset ℤ} {n k : ℕ} {g d z : ℂ} (S : Shape I O n)

include S

lemma negative (x : Coeff I) (k : ℕ) (g d z : ℂ) (i : O) (neg : i.val < 0) :
    rectanglePath I O k g d z x i = z * val x (i.val+k) := by
  rw [row,S.before _ (by omega),S.before _ neg,mul_zero,mul_zero,zero_add,zero_add]

/-- Everything past the last common singular value is zero. -/
theorem sharp_tail (k : ℕ) (g d : ℂ) {i : ℕ} (hi : n < i) :
    (rectanglePath I O k g d 0).singularValues i = 0 := by
  let A := rectanglePath I O k g d 0
  apply le_antisymm _ (A.singularValues_nonneg i)
  apply (A.singularValues_antitone (show n+1 ≤ i from hi)).trans
  apply upper_rows A 0 (n+1) le_rfl
  intro x h
  have z : A x = 0 := by
    ext j
    have := S.last _ j.property
    by_cases l : j.val < 0
    · rw [show A x j = _ from S.negative x k g d 0 j l,zero_mul]
      rfl
    simpa only [get _ j.property,PiLp.zero_apply] using h j.val (by omega) (by omega)
  rw [z,norm_zero,zero_mul]

theorem sharp_geometric_upper (k : ℕ) (hg : 0 < n → g ≠ 0) :
    (rectanglePath I O k g d 0).singularValues n ≤
      ‖pivot n g d‖ / Real.sqrt (geomEnergy n ‖-d/g‖) := by
  have p := Real.sqrt_pos.mpr (energy_pos n ‖-d/g‖)
  apply upper_rows _ 1 n (by positivity)
  intro x h
  have m := S.output 0 le_rfl (by omega)
  have b := mul_le_mul_of_nonneg_left (S.geometric_norm x hg h) (norm_nonneg (pivot n g d))
  rw [mul_left_comm,← norm_mul,← S.sharp_pivot x hg h,mul_comm (Real.sqrt _),
    ← le_div_iff₀ p,← div_mul_eq_mul_div] at b
  refine (distinguished _ m le_rfl b ?_).trans_eq (by ring)
  intro i ne
  have := S.last _ i.property
  rcases lt_or_gt_of_ne ne with l|l
  · rw [S.negative _ _ _ _ _ _ l,zero_mul,norm_zero]
  have e := h i.val (by omega) (by omega)
  rw [get _ i.property] at e
  rw [e,norm_zero]

theorem sharp_upper (k : ℕ) (hg : 0 < n → g ≠ 0) :
    (rectanglePath I O k g d 0).singularValues n ≤ ‖pivot n g d‖ :=
  (S.sharp_geometric_upper k hg).trans
    (div_le_self (norm_nonneg _) (Real.one_le_sqrt.mpr (energy_one _ _)))

theorem sharp_lower (k : ℕ) (hg : 0 < n → g ≠ 0) :
    ‖pivot n g d‖ / geomEnergy n ‖-d/g‖ ≤
      (rectanglePath I O k g d 0).singularValues n := by
  let A := rectanglePath I O k g d 0
  apply lower A (stepMap (segment (n+1)) I 0) (S.place le_rfl) (by rw [seg_dim]; omega)
  intro y
  let x := stepMap (segment (n+1)) I 0 y
  have sub (i : ℤ) (hi : i ∈ segment (n+1)) : i+0 ∈ I := by
    have := mem_seg.mp hi
    apply S.input <;> omega
  have supp : ‖x‖^2 = ∑ j ∈ Finset.range (n+1), ‖val x j‖^2 := by
    rw [show ‖x‖ = ‖y‖ from isometric_step 0 sub y,seg_energy]
    apply Finset.sum_congr rfl
    intro i h
    rw [Finset.mem_range] at h
    rw [get _ (S.input _ (by omega) (by omega)),show x = _ from rfl,step_coord]
    simp
  rw [div_mul_eq_mul_div,div_le_iff₀ (energy_pos _ _),mul_comm ‖A _‖]
  exact S.coercive k x supp hg

/-- The relative loss against the exact pivot is at most the squared
ratio, uniformly even if the number of positions grows. -/
theorem sharp_error (k : ℕ) (hg : 0 < n → g ≠ 0) :
    |(rectanglePath I O k g d 0).singularValues n - ‖pivot n g d‖| ≤
      ‖pivot n g d‖ * ‖-d/g‖^2 := by
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (S.sharp_upper k hg)),sub_le_comm]
  apply le_trans _ (S.sharp_lower k hg)
  rw [← mul_one_sub,le_div_iff₀ (energy_pos _ _),mul_assoc,mul_comm (1-_),energy_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (sub_le_self _ (by positivity))

end Shape

end Paths
end Chirp
#print axioms Chirp.Paths.Shape.sharp_tail
#print axioms Chirp.Paths.Shape.sharp_geometric_upper
#print axioms Chirp.Paths.Shape.sharp_upper
#print axioms Chirp.Paths.Shape.sharp_lower
#print axioms Chirp.Paths.Shape.sharp_error
