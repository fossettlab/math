import ShapeAreas
import ShapeBounds

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Shape

open Schedule
namespace Sweep
variable (S : Sweep)

variable {j : ℕ} {K D : ℝ}

lemma weighted_area (hj : 2 ≤ j) (hk : 0 < K)
    (lip : ∀ u ∈ Icc (0:ℝ) 1, |deriv S.p u - deriv S.p 0| ≤ K*u)
    (f : ℝ → ℝ) (cf : Continuous f) (pos : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ f u)
    (support : ∀ u ∈ Ioo (0:ℝ) 1, f u ≠ 0 → u ≤ 2 / j)
    (hd : 0 < D) (area : (∫ u in Ioo (0:ℝ) 1, f u) = 1/D) :
    |(∫ u in Ioo (0:ℝ) 1, deriv S.p u * f u) / (deriv S.p 0/D) - 1| ≤
      (2*K/deriv S.p 0) / j := by
  have b := S.rising 0 left
  have e : ContinuousOn (deriv S.p) (Icc 0 1) :=
    fun _ hu => (S.velocity hu).continuousAt.continuousWithinAt
  have i : IntegrableOn (fun u => deriv S.p u * f u) (Ioo 0 1) :=
    (e.mul cf.continuousOn).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have r : IntegrableOn f (Ioo 0 1) := cf.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have m : |(∫ u in Ioo (0:ℝ) 1, deriv S.p u * f u) -
      deriv S.p 0 * (∫ u in Ioo (0:ℝ) 1, f u)| ≤ K * (2/j) * (∫ u in Ioo (0:ℝ) 1, f u) := by
    rw [← integral_const_mul,← integral_const_mul,← integral_sub i (r.const_mul _)]
    apply abs_integral_le_integral_abs.trans
    apply setIntegral_mono_on (i.sub (r.const_mul _)).abs (r.const_mul _) measurableSet_Ioo
    intro u hu
    simp only [Pi.sub_apply,← sub_mul,abs_mul,abs_of_nonneg (pos u hu)]
    by_cases fz : f u = 0
    · simp [fz]
    exact mul_le_mul_of_nonneg_right ((lip u (Ioo_subset_Icc_self hu)).trans
      (mul_le_mul_of_nonneg_left (support u hu fz) hk.le)) (pos u hu)
  have p := div_pos b hd
  rw [area,mul_one_div,mul_one_div] at m
  rw [div_sub_one p.ne',abs_div,abs_of_pos p,div_le_iff₀ p]
  exact m.trans_eq (by field_simp)

theorem step_sizes :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 2 ≤ j →
      |(1 - level S.delay j) / (deriv S.p 0 / (2*j*(j+1:ℝ))) - 1| ≤ C/j ∧
      |S.jump j / (deriv S.p 0 / ((j:ℝ)*(j^2-1))) - 1| ≤ C/j := by
  obtain ⟨K,hk,_,h⟩ := bounded_slope (fun _ hu => S.velocity hu)
  have b := S.rising 0 left
  have lip (u) (hu : u ∈ Icc (0:ℝ) 1) := near_zero h hu
  refine ⟨2*K/deriv S.p 0,by positivity,?_⟩
  intro j hj
  have l : (2:ℝ) ≤ j := by exact_mod_cast hj
  have p : (0:ℝ) < j := by linarith
  have p' : 0 < (j:ℝ)^2-1 := by nlinarith
  rw [S.tail_integral (by omega),S.jump_integral hj]
  constructor
  · refine S.weighted_area hj hk lip _ (by unfold lengthAt; fun_prop) ?_ ?_
      (by positivity) (unit_areas hj).1
    · intro u hu
      exact le_min hu.1.le (le_max_right _ _)
    intro u hu hn
    apply (le_div_iff₀' p).mpr
    by_contra! w
    exact hn (by simp only [lengthAt,id_eq,max_eq_right (by linarith : 1-j*u ≤ 0),
      min_eq_right hu.1.le])
  refine S.weighted_area hj hk lip _ (by unfold portion lengthAt; fun_prop) ?_ ?_
      (by positivity) (unit_areas hj).2
  · intro u hu
    rw [portion_eq (by omega) hu.1.le]
    exact le_max_right _ _
  intro u hu hn
  have e := point_le hj (supported (by omega) hu.1 hn)
  rw [point_inverse] at e
  exact e

end Sweep

end Shape
end Chirp
#print axioms Chirp.Shape.Sweep.weighted_area
#print axioms Chirp.Shape.Sweep.step_sizes
