import ShapeLeft

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Shape

open Schedule
namespace Sweep
variable (S : Sweep)

variable {j : ℕ}

/-- When the active weight is decreasing on the whole support, the
test at the center simply keeps the portion below delay 1/j. -/
theorem center_integral (hj : 2 ≤ j) {r : ℝ}
    (small : ∀ x ∈ Ioo (-1:ℝ) 1, point j x < r)
    (anti : StrictAntiOn (fun t => S.weight (j-1) (S.p t)) (Ioo 0 r)) :
    S.fraction j 0 = (∫ q in Ioo (0:ℝ) 1, deriv S.p q * leftPart j q) / S.jump j := by
  have c := center_mem hj
  have m : 1/(j:ℝ) ∈ Ioo (0:ℝ) r := ⟨c.1,by simpa [point] using small 0 zero_mem⟩
  have z : leftPart j 1 = 0 := if_neg c.2.not_gt
  rw [fraction,cutoff,Real.exp_zero,mul_one,strict,add_sub_cancel_left,
    ← S.delay_integral _ z]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v _
  by_cases h : portion S.delay (j-1) v = 0
  · change (if _ then portion S.delay (j-1) v else 0) =
      if S.delay v < 1/(j:ℝ) then portion S.delay (j-1) v else 0
    simp [h]
  obtain ⟨x,hx,rfl⟩ := S.chart_support hj h
  have n : point j x ∈ Ioo (0:ℝ) r := ⟨(point_mem hj hx).1,small x hx⟩
  have w : S.center j < S.weight (j-1) (S.chart j x) ↔ point j x < 1/(j:ℝ) :=
    anti.lt_iff_gt m n
  unfold chart at w
  simp only [w,leftPart,chart,S.delay_p (point_mem hj hx),portion,lengthAt,id_eq]

theorem eventual_center :
    ∀ᶠ j : ℕ in atTop, S.fraction j 0 =
      (∫ q in Ioo (0:ℝ) 1, deriv S.p q * leftPart j q) / S.jump j := by
  obtain ⟨r,hr,h⟩ := S.initial_decrease
  filter_upwards [eventually_ge_atTop 2,point_small hr] with j hj small
  exact S.center_integral hj small (h _)

end Sweep

open Sweep
variable {α : ℝ} {j : ℕ}

lemma quadratic_decrease (ha : 0 < α) (ht : α < 1) (k : ℕ) :
    StrictAntiOn (fun q => (quadratic ha ht).weight k ((quadratic ha ht).p q)) (Ioo 0 (1/2)) := by
  let S := quadratic ha ht
  have gain (q : ℝ) : S.gain q = 1 / Real.sqrt α := by
    unfold S
    rw [Sweep.gain,quadratic_velocity]
    exact congrArg (· / Real.sqrt α) (norm_one (α := ℂ))
  intro x hx y hy lt
  have u : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,by linarith [hx.2]⟩
  have v : y ∈ Ioo (0:ℝ) 1 := ⟨hy.1,by linarith [hy.2]⟩
  have t : S.p y < 1/2 := (mul_lt_of_lt_one_left hy.1 ht).trans hy.2
  have p := Real.pi_pos
  have w : chord (S.p x) < chord (S.p y) := by
    have z := (S.inside u).1
    apply mul_lt_mul_of_pos_left _ two_pos
    apply Real.sin_lt_sin_of_lt_of_le_pi_div_two
    · linarith [mul_pos p z]
    · linarith [mul_lt_mul_of_pos_left t p]
    exact mul_lt_mul_of_pos_left
      (S.increasing (Ioo_subset_Icc_self u) (Ioo_subset_Icc_self v) lt) p
  change S.weight k (S.p y) < S.weight k (S.p x)
  rw [S.weight_at u,S.weight_at v,gain,gain]
  apply div_lt_div_of_pos_right _ (by positivity)
  apply pow_lt_pow_left₀ _ _ (Nat.succ_ne_zero _)
  · exact div_lt_div_of_pos_left (norm_pos_iff.mpr (S.nonzero 0 left))
      (chord_pos (S.inside u)) w
  exact div_nonneg (norm_nonneg _) (chord_pos (S.inside v)).le

/-- In the quadratic case the center is short of half by exactly
1/(2j) at every order j ≥ 3. The interval for j = 2 can cross the
turning point of the sine. -/
theorem quadratic_center_fraction (ha : 0 < α) (ht : α < 1) (hj : 3 ≤ j) :
    (curve α (j-1) (center α j) - plateau α (j-1)) /
      (plateau α j - plateau α (j-1)) = ((j:ℝ)-1)/(2*j) := by
  have i : 2 ≤ j := by omega
  have m : (3:ℝ) ≤ j := by exact_mod_cast hj
  have small (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) : point j x < 1/2 :=
    one_div_lt_one_div_of_lt two_pos (by linarith [hx.2])
  have h := (quadratic ha ht).center_integral i small (quadratic_decrease ha ht _)
  have z := (quadratic ha ht).jump_integral i
  have w : 0 < (plateau α j - plateau α (j-1)) := by
    rw [(quadratic_areas ha ht i).2]
    have : 0 < (j:ℝ)^2 - 1 := by nlinarith
    have : (0:ℝ) < j := by linarith
    positivity
  rw [fraction,cutoff,Real.exp_zero,mul_one,quadratic_center ha ht i,quadratic_curve,
    quadratic_level] at h
  simp only [quadratic_velocity,integral_const_mul,jump,quadratic_level] at z h
  rw [h,leftPart_area i,div_eq_iff w.ne',z,leftShare]
  ring

end Shape
end Chirp
#print axioms Chirp.Shape.Sweep.center_integral
#print axioms Chirp.Shape.Sweep.eventual_center
#print axioms Chirp.Shape.quadratic_decrease
#print axioms Chirp.Shape.quadratic_center_fraction
