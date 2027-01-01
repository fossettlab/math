import ShapeStrip
import ShapeLimit

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Shape

open Schedule
namespace Sweep
variable (S : Sweep)

variable {j : ℕ} {A d : ℝ}

/-- Compare the two weighted tests, provided they agree off one
short interval. This also handles the constant test for the denominator. -/
theorem compare_tests (hj : 2 ≤ j)
    (densityErr : ∀ x ∈ Ioo (-1:ℝ) 1, |S.density j x - deriv S.p 0 * tent x| ≤ A)
    (P Q : ℝ → Prop) [DecidablePred P] [DecidablePred Q]
    (mp : MeasurableSet {v | P v}) (mq : MeasurableSet {x | Q x})
    (s : ℝ) (hd : 0 ≤ d)
    (agree : ∀ x ∈ Ioo (-1:ℝ) 1, x ∉ Icc (s-d) (s+d) → (P (S.chart j x) ↔ Q x)) :
    |(j:ℝ)^3 * (∫ v in Ioo (0:ℝ) 1, if P v then portion S.delay (j-1) v else 0) -
      deriv S.p 0 * (∫ x in Ioo (-1:ℝ) 1, if Q x then tent x else 0)| ≤
        2*A + 2*d*deriv S.p 0 := by
  let f (v : ℝ) := if P v then (1:ℝ) else 0
  let g (x : ℝ) := if Q x then (1:ℝ) else 0
  have p : Measurable f := Measurable.ite mp measurable_const measurable_const
  have q : Measurable g := Measurable.ite mq measurable_const measurable_const
  have c : ContinuousOn (S.chart j) (Ioo (-1:ℝ) 1) :=
    fun x hx => (S.chart_deriv hj hx).continuousAt.continuousWithinAt
  have b := S.rising 0 left
  have mf : AEStronglyMeasurable (fun x => S.density j x * f (S.chart j x))
      (volume.restrict (Ioo (-1:ℝ) 1)) :=
    ((S.continuous_density hj).aestronglyMeasurable measurableSet_Ioo).mul
      (p.comp_aemeasurable (c.aemeasurable measurableSet_Ioo)).aestronglyMeasurable
  have mg : Measurable (fun x => deriv S.p 0 * tent x * g x) :=
    (measurable_const.mul (show Continuous tent by unfold tent; fun_prop).measurable).mul q
  have gb (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) : |deriv S.p 0 * tent x| ≤ deriv S.p 0 := by
    rw [abs_of_pos (mul_pos b (tent_pos hx))]
    exact mul_le_of_le_one_right b.le tent_le
  have h := strip_integral (s := s) b.le hd mf mg.aestronglyMeasurable
    (fun x hx => by simp only [g,mul_ite,mul_one,mul_zero]; split; exact gb x hx; simp [b.le])
    (fun x hx => by
      simp only [f,g,mul_ite,mul_one,mul_zero]
      exact strip_test (gb x hx) (densityErr x hx) _ _ (agree x hx))
  rw [← S.substitution hj f] at h
  rw [← integral_const_mul (deriv S.p 0)]
  simpa only [f,g,mul_ite,mul_one,mul_zero] using h

theorem scaled_height :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 2 ≤ j →
      |(j:ℝ)^3 * S.jump j - deriv S.p 0| ≤ C/j := by
  obtain ⟨A,a,r⟩ := S.density_rate
  refine ⟨2*A,by positivity,?_⟩
  intro j hj
  have h := S.compare_tests hj (r j hj) (fun _ => True) (fun _ => True)
    (by simp) (by simp) 0 (le_refl 0) (fun _ _ _ => Iff.rfl)
  rw [S.jump_eq (by omega)]
  simpa only [if_true,tent_mass,mul_one,mul_zero,zero_mul,add_zero,mul_div_assoc] using h

end Sweep

end Shape
end Chirp
#print axioms Chirp.Shape.Sweep.compare_tests
#print axioms Chirp.Shape.Sweep.scaled_height
