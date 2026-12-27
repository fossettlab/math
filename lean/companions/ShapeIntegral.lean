import ShapeSecant

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Shape

open Schedule
namespace Sweep
variable (S : Sweep)

variable {j : ℕ} {x : ℝ}

lemma continuous_density (hj : 2 ≤ j) : ContinuousOn (S.density j) (Ioo (-1:ℝ) 1) := by
  intro x hx
  have p := (point_deriv hj hx).continuousAt
  have d := (S.velocity (Ioo_subset_Icc_self (point_mem hj hx))).continuousAt
  have t : ContinuousAt tent x := by unfold tent; fun_prop
  exact ((((continuousAt_const.mul p).pow 3).mul (d.comp p)).mul t).continuousWithinAt

theorem density_limit (hx : x ∈ Ioo (-1:ℝ) 1) :
    Tendsto (fun j => S.density j x) atTop (𝓝 (deriv S.p 0 * tent x)) := by
  have d := (S.velocity left).continuousAt.tendsto.comp (point_limit hx)
  simpa only [one_pow,one_mul] using!
    ((((scaled_point_limit hx).pow 3).mul d).mul_const (tent x))

theorem density_bound : ∃ C : ℝ, ∀ j : ℕ, 2 ≤ j → ∀ x ∈ Ioo (-1:ℝ) 1,
    ‖S.density j x‖ ≤ C := by
  have d : ContinuousOn (deriv S.p) (Icc (0:ℝ) 1) :=
    fun u hu => (S.velocity hu).continuousAt.continuousWithinAt
  obtain ⟨C,b⟩ := isCompact_Icc.exists_bound_of_continuousOn d
  refine ⟨2^3 * C,?_⟩
  intro j hj x hx
  have r := point_bound hj hx
  have w : ‖tent x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (tent_pos hx).le,tent]
    exact sub_le_self _ (abs_nonneg _)
  have m : ‖(j:ℝ) * point j x‖ ^ 3 ≤ 2^3 := by
    rw [Real.norm_of_nonneg r.1.le]
    exact pow_le_pow_left₀ r.1.le r.2 3
  rw [density,norm_mul,norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (by positivity) w).trans
    (mul_le_mul m (b _ (Ioo_subset_Icc_self (point_mem hj hx))) (norm_nonneg _) (by norm_num))

/-- A single dominated-convergence step for the full jump and the
tested part of it. Limits of tests are needed only almost everywhere. -/
theorem integral_limit (g : ℕ → ℝ → ℝ) (h : ℝ → ℝ)
    (hm : ∀ j, Measurable (g j)) (hb : ∀ j v, ‖g j v‖ ≤ 1)
    (ht : ∀ᵐ x ∂volume.restrict (Ioo (-1:ℝ) 1),
      Tendsto (fun j => g j (S.chart j x)) atTop (𝓝 (h x))) :
    Tendsto (fun j : ℕ => (j:ℝ)^3 *
        ∫ v in Ioo (0:ℝ) 1, portion S.delay (j-1) v * g j v)
      atTop (𝓝 (deriv S.p 0 * ∫ x in Ioo (-1:ℝ) 1, tent x * h x)) := by
  obtain ⟨C,b⟩ := S.density_bound
  let F (j : ℕ) (x : ℝ) := S.density j x * g j (S.chart j x)
  have r : Tendsto (fun j => ∫ x in Ioo (-1:ℝ) 1, F j x) atTop
      (𝓝 (∫ x in Ioo (-1:ℝ) 1, deriv S.p 0 * (tent x * h x))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    · filter_upwards [eventually_ge_atTop 2] with j hj
      have p : ContinuousOn (S.chart j) (Ioo (-1:ℝ) 1) :=
        fun _ hx => (S.chart_deriv hj hx).continuousAt.continuousWithinAt
      exact ((S.continuous_density hj).aestronglyMeasurable measurableSet_Ioo).mul
        ((hm j).comp_aemeasurable (p.aemeasurable measurableSet_Ioo)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 2] with j hj
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      unfold F
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hb j _)).trans (b j hj x hx)
    · exact integrableOn_const measure_Ioo_lt_top.ne
    filter_upwards [ht,ae_restrict_mem measurableSet_Ioo] with x hx w
    rw [← mul_assoc]
    exact (S.density_limit w).mul hx
  rw [integral_const_mul] at r
  apply r.congr'
  filter_upwards [eventually_ge_atTop 2] with j hj
  exact (S.substitution hj (g j)).symm

end Sweep

end Shape
end Chirp
#print axioms Chirp.Shape.Sweep.density_limit
#print axioms Chirp.Shape.Sweep.density_bound
#print axioms Chirp.Shape.Sweep.integral_limit
