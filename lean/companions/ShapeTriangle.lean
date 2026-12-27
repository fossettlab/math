import ShapeTent

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Shape

lemma left_area {c : ℝ} (l : -1 ≤ c) (r : c ≤ 0) :
    (∫ x in (-1:ℝ)..c, tent x) = (1+c)^2/2 := by
  have h : EqOn tent (fun x => 1+x) (Ioo (-1:ℝ) c) := by
    intro x hx
    simp only [tent,abs_of_nonpos (hx.2.le.trans r),sub_neg_eq_add]
  rw [intervalIntegral.integral_of_le l,integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo h,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le l,
    intervalIntegral.integral_add (by exact intervalIntegrable_const)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const,smul_eq_mul,integral_id]
  ring

lemma right_area {c : ℝ} (l : 0 ≤ c) :
    (∫ x in (0:ℝ)..c, tent x) = c-c^2/2 := by
  have h : EqOn tent (fun x => 1-x) (Ioo (0:ℝ) c) := by
    intro x hx
    simp only [tent,abs_of_pos hx.1]
  rw [intervalIntegral.integral_of_le l,integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo h,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le l,
    intervalIntegral.integral_sub (by exact intervalIntegrable_const)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const,smul_eq_mul,integral_id]
  ring

lemma both_areas {c : ℝ} (hc : 0 ≤ c) :
    (∫ x in (-1:ℝ)..c, tent x) = 1-(1-c)^2/2 := by
  have h : Continuous tent := by unfold tent; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable _ 0)
    (h.intervalIntegrable _ _),left_area (by norm_num) le_rfl,right_area hc]
  ring

theorem tent_mass : (∫ x in Ioo (-1:ℝ) 1, tent x) = 1 := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num),
    both_areas zero_le_one]
  norm_num

variable {s : ℝ}

lemma triangular_cut (hl : -1 ≤ s) (hu : s ≤ 1) :
    triangular s = ∫ x in (-1:ℝ)..(-s), tent x := by
  have h : (fun x => if x < -s then tent x else 0) = (Iio (-s)).indicator tent := by
    ext; simp [indicator]
  have i : Ioo (-1:ℝ) 1 ∩ Iio (-s) = Ioo (-1) (-s) := by ext; simp; grind
  rw [triangular,h,setIntegral_indicator measurableSet_Iio,i,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by linarith)]

theorem triangular_full (hs : s ≤ -1) : triangular s = 1 := by
  refine Eq.trans ?_ tent_mass
  unfold triangular
  apply setIntegral_congr_fun measurableSet_Ioo
  exact fun x hx => if_pos (by linarith [hx.2])

theorem triangular_empty (hs : 1 ≤ s) : triangular s = 0 := by
  unfold triangular
  apply setIntegral_eq_zero_of_forall_eq_zero
  exact fun x hx => if_neg (by linarith [hx.1])

theorem triangular_half : triangular 0 = 1/2 := by
  rw [triangular_cut (by norm_num) (by norm_num),neg_zero,left_area (by norm_num) le_rfl]
  norm_num

/-- The triangular distribution function evaluated at minus s. -/
theorem triangular_formula (s : ℝ) :
    triangular s = if s ≤ -1 then 1 else if s ≤ 0 then 1-(1+s)^2/2
      else if s ≤ 1 then (1-s)^2/2 else 0 := by
  split
  · exact triangular_full ‹_›
  split
  · rw [triangular_cut (by linarith) (by linarith),both_areas (by linarith),sub_neg_eq_add]
  split
  · rw [triangular_cut (by linarith) (by linarith),left_area (by linarith) (by linarith),← sub_eq_add_neg]
  exact triangular_empty (by linarith)

end Shape
end Chirp
#print axioms Chirp.Shape.tent_mass
#print axioms Chirp.Shape.triangular_full
#print axioms Chirp.Shape.triangular_empty
#print axioms Chirp.Shape.triangular_half
#print axioms Chirp.Shape.triangular_formula
