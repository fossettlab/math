import ShapeBounds
import ShapeRatio

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Shape

/-- The vanishing factor buys a derivative at the endpoint. The
second factor need only be C¹, including when it contains p'. -/
theorem product_slope {u g : ℝ → ℝ} (h0 : u 0 = 0)
    (hu : ∀ x ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 u x)
    (hg : ∀ x ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 g x) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Icc (0:ℝ) 1,
      |deriv (fun t => u t * g t) x - deriv (fun t => u t * g t) 0| ≤ K*x := by
  obtain ⟨A,a,da,la⟩ := bounded_slope (fun x hx => (hu x hx).of_le (by norm_num))
  obtain ⟨B,b,_,lb⟩ := bounded_slope (fun x hx => (hu x hx).derivWithin le_rfl)
  obtain ⟨C,c,dc,lc⟩ := bounded_slope hg
  refine ⟨A*C + B*|g 0| + A*C,by positivity,?_⟩
  intro x hx
  have d (y) (hy : y ∈ Icc (0:ℝ) 1) :
      deriv (fun t => u t * g t) y = deriv u y * g y + u y * deriv g y :=
    (((hu y hy).differentiableAt (by norm_num)).hasDerivAt.mul
      ((hg y hy).differentiableAt one_ne_zero).hasDerivAt).deriv
  have lu : |u x| ≤ A*x := by simpa only [h0,sub_zero] using near_zero la hx
  have h := hx.1
  rw [d x hx,d 0 Sweep.left,h0,zero_mul,add_zero,
    show deriv u x * g x + u x * deriv g x - deriv u 0 * g 0 =
      deriv u x * (g x - g 0) + (deriv u x - deriv u 0)*g 0 + u x * deriv g x by ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul]
  calc
    _ ≤ A*(C*x) + B*x*|g 0| + A*x*C := add_le_add (add_le_add
      (mul_le_mul (da _ hx) (near_zero lc hx) (abs_nonneg _) a.le)
      (mul_le_mul_of_nonneg_right (near_zero lb hx) (abs_nonneg _)))
      (mul_le_mul lu (dc _ hx) (abs_nonneg _) (by positivity))
    _ = _ := by ring

namespace Sweep
variable (S : Sweep)

theorem scale_slope :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Icc (0:ℝ) 1, |deriv S.scale x - deriv S.scale 0| ≤ K*x := by
  apply product_slope (u := fun t => chord (S.p t)) (g := S.gain) _ _ (fun _ hx => S.gain_smooth hx)
  · simp [S.zero,chord]
  intro x hx
  have c : ContDiffAt ℝ 2 chord (S.p x) := by unfold chord; fun_prop
  exact c.comp x (S.regular _ hx)

theorem log_gain :
    ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, 2 ≤ j → ∀ x ∈ Ioo (-1:ℝ) 1,
      |Real.log (S.gain (point j x) / S.gain (point j 0))| ≤ K/j := by
  obtain ⟨C,c,_,lip⟩ := bounded_slope (fun x hx =>
    (S.gain_smooth hx).log (S.gain_pos hx).ne')
  refine ⟨2*C,by positivity,?_⟩
  intro j hj x hx
  have m := point_mem hj hx
  have n := point_mem hj zero_mem
  have l : |point j x - point j 0| ≤ 2/j := abs_sub_le_iff.mpr
    ⟨(sub_le_self _ n.1.le).trans (point_le hj hx),
      (sub_le_self _ m.1.le).trans (point_le hj zero_mem)⟩
  have pm := Ioo_subset_Icc_self m
  have pn := Ioo_subset_Icc_self n
  rw [Real.log_div (S.gain_pos pm).ne' (S.gain_pos pn).ne']
  exact (lip _ pn _ pm).trans
    ((mul_le_mul_of_nonneg_left l c.le).trans_eq (by ring))

end Sweep

end Shape
end Chirp
#print axioms Chirp.Shape.product_slope
#print axioms Chirp.Shape.Sweep.scale_slope
#print axioms Chirp.Shape.Sweep.log_gain
