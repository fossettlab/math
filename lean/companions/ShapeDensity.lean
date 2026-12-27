import ShapeBounds
import ShapeIntegral

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Shape

lemma tent_le {x : ℝ} : tent x ≤ 1 := sub_le_self _ (abs_nonneg _)

lemma cube_error {u q : ℝ} (p : 0 < u) (r : u ≤ 2) (h : |u-1| ≤ q) :
    |u^3 - 1| ≤ 7*q := by
  rw [show u^3 - 1 = (u^2+u+1)*(u-1) by ring,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ u^2+u+1)]
  exact mul_le_mul (by nlinarith) h (abs_nonneg _) (by norm_num)

namespace Sweep
variable (S : Sweep)

theorem density_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 2 ≤ j → ∀ x ∈ Ioo (-1:ℝ) 1,
      |S.density j x - deriv S.p 0 * tent x| ≤ C/j := by
  obtain ⟨A,a,_,lip⟩ := bounded_slope (fun _ hu => S.velocity hu)
  have b := S.rising 0 left
  refine ⟨2*(8*A + 7*deriv S.p 0),by positivity,?_⟩
  intro j hj x hx
  let u := (j:ℝ)*point j x
  obtain ⟨p,r⟩ := point_bound hj hx
  have m := point_mem hj hx
  have h : |u - 1| ≤ point j x := by
    rw [show u - 1 = x * point j x from point_mul hj hx,abs_mul,abs_of_pos m.1]
    exact mul_le_of_le_one_left m.1.le (abs_lt.mpr hx).le
  have h₃ : |u^3| ≤ 8 := by
    rw [abs_of_nonneg (pow_nonneg p.le _)]
    exact (pow_le_pow_left₀ p.le r 3).trans (by norm_num)
  have v := near_zero lip (Ioo_subset_Icc_self m)
  rw [density,← sub_mul,abs_mul,abs_of_pos (tent_pos hx)]
  apply (mul_le_of_le_one_right (abs_nonneg _) tent_le).trans
  rw [show u^3 * deriv S.p (point j x) - deriv S.p 0 =
    u^3 * (deriv S.p (point j x) - deriv S.p 0) + (u^3-1) * deriv S.p 0 by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos b]
  calc
    _ ≤ 8 * (A * point j x) + 7 * point j x * deriv S.p 0 :=
      add_le_add (mul_le_mul h₃ v (abs_nonneg _) (by norm_num))
        (mul_le_mul_of_nonneg_right (cube_error p r h) b.le)
    _ = (8*A + 7*deriv S.p 0)*point j x := by ring
    _ ≤ (8*A + 7*deriv S.p 0)*(2/j) := mul_le_mul_of_nonneg_left (point_le hj hx) (by positivity)
    _ = _ := by ring

end Sweep

end Shape
end Chirp
#print axioms Chirp.Shape.cube_error
#print axioms Chirp.Shape.Sweep.density_rate
