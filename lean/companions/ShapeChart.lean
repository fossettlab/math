import ShapeSweep
import Mathlib.MeasureTheory.Function.JacobianOneDim

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Shape

open Schedule
variable {j : ℕ} {x : ℝ}

theorem point_deriv (hj : 2 ≤ j) (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (point j) (point j x ^ 2) x := by
  have nz := (one_div_pos.mp (point_mem hj hx).1).ne'
  have d := ((hasDerivAt_id' x).const_sub (j:ℝ)).inv nz
  unfold point
  simpa only [one_div,Pi.inv_def,neg_neg,inv_pow] using d

lemma point_inj (hj : 2 ≤ j) : InjOn (point j) (Ioo (-1:ℝ) 1) := by
  intro x hx y hy h
  have e := point_mul hj hx
  rw [h,point_mul hj hy] at e
  exact mul_right_cancel₀ (point_mem hj hy).1.ne' e.symm

namespace Sweep
variable (S : Sweep)

/-- The frequency corresponding to the reciprocal delay coordinate. -/
def chart (j : ℕ) (x : ℝ) := S.p (point j x)

def density (j : ℕ) (x : ℝ) :=
  (j * point j x)^3 * deriv S.p (point j x) * tent x

theorem chart_deriv (hj : 2 ≤ j) (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (S.chart j) (deriv S.p (point j x) * point j x^2) x :=
  (S.slope (Ioo_subset_Icc_self (point_mem hj hx))).comp x (point_deriv hj hx)

lemma chart_inj (hj : 2 ≤ j) : InjOn (S.chart j) (Ioo (-1:ℝ) 1) := by
  intro x hx y hy h
  exact point_inj hj hx hy (S.increasing.injOn (Ioo_subset_Icc_self (point_mem hj hx))
    (Ioo_subset_Icc_self (point_mem hj hy)) h)

lemma chart_portion (hj : 2 ≤ j) (hx : x ∈ Ioo (-1:ℝ) 1) :
    portion S.delay (j-1) (S.chart j x) = point j x * tent x :=
  portion_point hj hx (S.delay_p (point_mem hj hx))

theorem chart_support (hj : 2 ≤ j) {v : ℝ} (h : portion S.delay (j-1) v ≠ 0) :
    v ∈ S.chart j '' Ioo (-1:ℝ) 1 := by
  have m := S.delay_range v
  have x := supported (by omega : 1 ≤ j) m.1 h
  have l := (point_mem hj x).2
  rw [point_inverse] at l
  exact ⟨_,x,by rw [chart,point_inverse]; exact (S.delay_small l).2⟩

/-- Exact change of variables for any multiplier on frequency.
The two powers from the derivative and one from L_j give q cubed.
The equality uses the Bochner integral convention on both sides. -/
theorem substitution (hj : 2 ≤ j) (g : ℝ → ℝ) :
    (j:ℝ)^3 * (∫ v in Ioo (0:ℝ) 1, portion S.delay (j-1) v * g v) =
      ∫ x in Ioo (-1:ℝ) 1, S.density j x * g (S.chart j x) := by
  let f (v : ℝ) := portion S.delay (j-1) v * g v
  have sub : S.chart j '' Ioo (-1:ℝ) 1 ⊆ Ioo 0 1 := by
    rintro _ ⟨x,hx,rfl⟩
    exact S.inside (point_mem hj hx)
  have z (v : ℝ) (h : v ∉ S.chart j '' Ioo (-1:ℝ) 1) : f v = 0 := by
    have e : portion S.delay (j-1) v = 0 := by_contra fun a => h (S.chart_support hj a)
    exact mul_eq_zero_of_left e _
  have full : (∫ v in Ioo (0:ℝ) 1, f v) = ∫ v, f v :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun v h => z v fun a => h (sub a)
  have localize : (∫ v in S.chart j '' Ioo (-1:ℝ) 1, f v) = ∫ v, f v :=
    setIntegral_eq_integral_of_forall_compl_eq_zero z
  have jac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun x hx => (S.chart_deriv hj hx).hasDerivWithinAt) (S.chart_inj hj) f
  change (j:ℝ)^3 * (∫ v in Ioo (0:ℝ) 1, f v) = _
  rw [full,← localize,jac,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have a := S.rising _ (Ioo_subset_Icc_self (point_mem hj hx))
  simp only [f,smul_eq_mul,abs_of_nonneg (mul_nonneg a.le (sq_nonneg _)),
    S.chart_portion hj hx,density]
  ring

end Sweep

end Shape
end Chirp
#print axioms Chirp.Shape.point_deriv
#print axioms Chirp.Shape.Sweep.chart_deriv
#print axioms Chirp.Shape.Sweep.chart_support
#print axioms Chirp.Shape.Sweep.substitution
