import ShapeIntegral
import ShapeTriangle
import ShapeTies

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Shape

open Schedule
namespace Sweep
variable (S : Sweep)

variable {s x : ℝ} {t : ℕ → ℝ}

/-- The jth step has height P_j - P_{j-1}. -/
def jump (j : ℕ) := level S.delay j - level S.delay (j-1)

def cutoff (j : ℕ) (s : ℝ) := S.center j * Real.exp s

def fraction (j : ℕ) (s : ℝ) :=
  (strict S.delay S.weight (j-1) (S.cutoff j s) - level S.delay (j-1)) / S.jump j

theorem jump_eq {j : ℕ} (hj : 1 ≤ j) :
    S.jump j = ∫ v in Ioo (0:ℝ) 1, portion S.delay (j-1) v := by
  have h := S.layers.jump (j-1)
  rw [Nat.sub_add_cancel hj] at h
  exact sub_eq_of_eq_add' h.symm

theorem jump_limit :
    Tendsto (fun j : ℕ => (j:ℝ)^3 * S.jump j) atTop (𝓝 (deriv S.p 0)) := by
  have h := S.integral_limit (fun _ _ => 1) (fun _ => 1)
    (fun _ => measurable_const) (fun _ _ => by simp) (Eventually.of_forall fun _ => tendsto_const_nhds)
  simp only [mul_one,tent_mass] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with j hj
  rw [S.jump_eq hj]

theorem jump_positive : ∀ᶠ j : ℕ in atTop, 0 < S.jump j := by
  filter_upwards [S.jump_limit.eventually (lt_mem_nhds (S.rising 0 left))] with j h
  exact pos_of_mul_pos_right h (by positivity)

lemma test_eventually (ht : Tendsto t atTop (𝓝 s))
    (hx : x ∈ Ioo (-1:ℝ) 1) (ne : x ≠ -s) :
    ∀ᶠ j : ℕ in atTop, S.cutoff j (t j) < S.weight (j-1) (S.chart j x) ↔ x < -s := by
  have r := S.ratio_limit hx
  have v := Real.continuous_exp.continuousAt.tendsto.comp ht
  rcases lt_or_gt_of_ne ne with h|h
  · filter_upwards [eventually_ge_atTop 2,v.eventually_lt r (Real.exp_lt_exp.mpr (by linarith))]
      with j hj z
    exact iff_of_true ((lt_div_iff₀' (S.center_pos hj)).mp z) h
  filter_upwards [eventually_ge_atTop 2,r.eventually_lt v (Real.exp_lt_exp.mpr (by linarith))]
    with j hj z
  exact iff_of_false ((div_lt_iff₀' (S.center_pos hj)).mp z).not_gt h.not_gt

theorem tested_limit (ht : Tendsto t atTop (𝓝 s)) :
    Tendsto (fun j : ℕ => (j:ℝ)^3 *
      (strict S.delay S.weight (j-1) (S.cutoff j (t j)) - level S.delay (j-1)))
      atTop (𝓝 (deriv S.p 0 * triangular s)) := by
  let g (j : ℕ) (v : ℝ) := if S.cutoff j (t j) < S.weight (j-1) v then (1:ℝ) else 0
  have m (j : ℕ) : Measurable (g j) :=
    Measurable.ite (measurableSet_lt measurable_const (S.layers.mw _)) measurable_const measurable_const
  have b (j : ℕ) (v : ℝ) : ‖g j v‖ ≤ 1 := by unfold g; split <;> simp
  have h := S.integral_limit g (fun x => if x < -s then 1 else 0) m b (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae (volume.ae_ne (-s))]
      with x hx n
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [S.test_eventually ht hx n] with j e
    simp only [g,e])
  simpa only [g,mul_ite,mul_one,mul_zero,strict,add_sub_cancel_left,triangular] using h

/-- Equation (7), even for displacements tending to the stated one. -/
theorem moving_limit (ht : Tendsto t atTop (𝓝 s)) :
    Tendsto (fun j => S.fraction j (t j)) atTop (𝓝 (triangular s)) := by
  have h := (S.tested_limit ht).div S.jump_limit (S.rising 0 left).ne'
  rw [mul_div_cancel_left₀ _ (S.rising 0 left).ne'] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with j hj
  exact mul_div_mul_left _ _ (by positivity)

theorem strict_limit (s : ℝ) :
    Tendsto (fun j => S.fraction j s) atTop (𝓝 (triangular s)) :=
  S.moving_limit tendsto_const_nhds

theorem weak_limit (s : ℝ) :
    Tendsto (fun j : ℕ =>
      (weak S.delay S.weight (j-1) (S.cutoff j s) - level S.delay (j-1)) / S.jump j)
      atTop (𝓝 (triangular s)) := by
  apply (S.strict_limit s).congr'
  filter_upwards [S.eventual_agreement] with j h
  rw [h]
  rfl

end Sweep

end Shape
end Chirp
#print axioms Chirp.Shape.Sweep.jump_eq
#print axioms Chirp.Shape.Sweep.jump_limit
#print axioms Chirp.Shape.Sweep.jump_positive
#print axioms Chirp.Shape.Sweep.tested_limit
#print axioms Chirp.Shape.Sweep.moving_limit
#print axioms Chirp.Shape.Sweep.strict_limit
#print axioms Chirp.Shape.Sweep.weak_limit
