import ShapeQuadratic

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Shape

open Schedule
variable {j : ℕ} {α : ℝ}

namespace Sweep
variable (S : Sweep)

/-- Change variables on the active band. The collapsed exterior
has delay 1 and contributes nothing for these integrands. -/
theorem delay_integral (g : ℝ → ℝ) (h : g 1 = 0) :
    (∫ v in Ioo (0:ℝ) 1, g (S.delay v)) = ∫ q in Ioo (0:ℝ) 1, deriv S.p q * g q := by
  have zero (v : ℝ) (hv : v ∉ S.p '' Ioo 0 1) : g (S.delay v) = 0 := by
    rw [S.active_image] at hv
    rw [delay,if_neg hv,h]
  have full : (∫ v in Ioo (0:ℝ) 1, g (S.delay v)) = ∫ v, g (S.delay v) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv =>
      zero v (by rintro ⟨q,hq,rfl⟩; exact hv (S.inside hq))
  have band : (∫ v in S.p '' Ioo 0 1, g (S.delay v)) = ∫ v, g (S.delay v) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero zero
  have jac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun q hq => (S.slope (Ioo_subset_Icc_self hq)).hasDerivWithinAt)
    (S.increasing.injOn.mono Ioo_subset_Icc_self) (fun v => g (S.delay v))
  rw [full,← band,jac]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro q hq
  simp only [smul_eq_mul,abs_of_pos (S.rising q (Ioo_subset_Icc_self hq)),S.delay_p hq]

lemma length_one (hj : 1 ≤ j) : lengthAt id j 1 = 0 := by
  have l : (1:ℝ) ≤ j := by exact_mod_cast hj
  simp [lengthAt,sub_nonpos.mpr l]

theorem tail_integral (hj : 1 ≤ j) :
    1 - level S.delay j = ∫ q in Ioo (0:ℝ) 1, deriv S.p q * lengthAt id j q := by
  rw [level,sub_sub_cancel]
  exact S.delay_integral _ (length_one hj)

theorem jump_integral (hj : 2 ≤ j) :
    S.jump j = ∫ q in Ioo (0:ℝ) 1, deriv S.p q * portion id (j-1) q := by
  rw [S.jump_eq (by omega)]
  apply S.delay_integral (portion id (j-1))
  rw [portion,length_one (by omega),length_one (by omega),sub_zero]

end Sweep

theorem quadratic_areas (ha : 0 < α) (ht : α < 1) (hj : 2 ≤ j) :
    1 - plateau α j = α / (2*j*(j+1:ℝ)) ∧
    plateau α j - plateau α (j-1) = α / ((j:ℝ)*(j^2-1)) := by
  have l : (2:ℝ) ≤ j := by exact_mod_cast hj
  rw [plateau_value ha ht,if_neg (by omega),plateau_value ha ht,if_neg (by omega),
    Nat.cast_sub (by omega),Nat.cast_one,sub_add_cancel,sub_sub_cancel]
  refine ⟨rfl,?_⟩
  rw [show (j:ℝ)^2-1 = (j-1:ℝ)*(j+1) by ring]
  have p : (0:ℝ) < j := by linarith
  have m : 0 < (j:ℝ)-1 := by linarith
  field_simp
  ring

/-- Recover the two unweighted areas from the slope-1/2 sweep. -/
theorem unit_areas (hj : 2 ≤ j) :
    (∫ u in Ioo (0:ℝ) 1, lengthAt id j u) = 1 / (2*j*(j+1:ℝ)) ∧
    (∫ u in Ioo (0:ℝ) 1, portion id (j-1) u) = 1 / ((j:ℝ)*(j^2-1)) := by
  have ha : (0:ℝ) < 1/2 := by norm_num
  have ht : (1:ℝ)/2 < 1 := by norm_num
  have a := (quadratic ha ht).tail_integral (by omega : 1 ≤ j)
  have b := (quadratic ha ht).jump_integral hj
  obtain ⟨x,y⟩ := quadratic_areas ha ht hj
  rw [quadratic_level,x] at a
  rw [Sweep.jump,quadratic_level,y] at b
  simp only [quadratic_velocity,integral_const_mul] at a b
  constructor <;> apply mul_left_cancel₀ ha.ne' <;> rw [mul_one_div] <;> symm <;> assumption

end Shape
end Chirp
#print axioms Chirp.Shape.Sweep.delay_integral
#print axioms Chirp.Shape.Sweep.tail_integral
#print axioms Chirp.Shape.Sweep.jump_integral
#print axioms Chirp.Shape.quadratic_areas
#print axioms Chirp.Shape.unit_areas
