import ShapeSecant

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Shape

variable {f : ℝ → ℝ} {C a b t : ℝ}

/-- A single bound for the derivative and all secants of a C¹
function on the delay interval. -/
theorem bounded_slope (h : ∀ u ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 f u) :
    ∃ K : ℝ, 0 < K ∧ (∀ u ∈ Icc (0:ℝ) 1, |deriv f u| ≤ K) ∧
      ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |f y - f x| ≤ K * |y-x| := by
  have d : ContinuousOn (deriv f) (Icc (0:ℝ) 1) :=
    fun u hu => ((h u hu).derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨k,hk⟩ := isCompact_Icc.exists_bound_of_continuousOn d
  have up (u) (hu : u ∈ Icc (0:ℝ) 1) : |deriv f u| ≤ max k 1 := by
    rw [← Real.norm_eq_abs]
    exact le_max_of_le_left (hk u hu)
  refine ⟨max k 1,lt_max_of_lt_right zero_lt_one,up,?_⟩
  intro x hx y hy
  have sub := uIcc_subset_Icc hx hy
  obtain ⟨z,hz,q⟩ := secant_mean (fun s hs => (h s (sub hs)).differentiableAt one_ne_zero)
  rw [← secant_mul f x y,abs_mul,q]
  exact mul_le_mul_of_nonneg_right (up z (sub hz)) (abs_nonneg _)

lemma near_zero (h : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
    |f y - f x| ≤ C * |y-x|) (ha : a ∈ Icc (0:ℝ) 1) :
    |f a - f 0| ≤ C*a := by
  simpa only [sub_zero,abs_of_nonneg ha.1] using h 0 Sweep.left a ha

lemma bounded_secant (h : ∀ u ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ f u)
    (hC : 0 ≤ C) (d : ∀ u ∈ Icc (0:ℝ) 1, |deriv f u - deriv f 0| ≤ C*u)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (at' : a ≤ t) (bt : b ≤ t) :
    |secant f a b - deriv f 0| ≤ C*t := by
  have sub := uIcc_subset_Icc ha hb
  obtain ⟨z,hz,q⟩ := secant_mean (fun s hs => h s (sub hs))
  rw [q]
  exact (d _ (sub hz)).trans (mul_le_mul_of_nonneg_left (hz.2.trans (max_le at' bt)) hC)

lemma point_le {x : ℝ} {j : ℕ} (hj : 2 ≤ j) (hx : x ∈ Ioo (-1:ℝ) 1) :
    point j x ≤ 2 / j := by
  have p : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  exact (le_div_iff₀' p).mpr (point_bound hj hx).2

end Shape
end Chirp
#print axioms Chirp.Shape.bounded_slope
#print axioms Chirp.Shape.bounded_secant
