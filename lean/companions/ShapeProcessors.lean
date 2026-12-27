import ShapeIterated
import ShapeQuadratic
import SectionFourRealization

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Shape

open Schedule Causal
variable {α : ℝ}

theorem quadratic_limit (ha : 0 < α) (ht : α < 1) (s : ℝ) :
    Tendsto (fun j : ℕ =>
      (curve α (j-1) (center α j * Real.exp s) - plateau α (j-1)) /
        (plateau α j - plateau α (j-1))) atTop (𝓝 (triangular s)) := by
  apply ((quadratic ha ht).strict_limit s).congr'
  filter_upwards [eventually_ge_atTop 2] with j hj
  rw [Sweep.fraction,Sweep.jump,Sweep.cutoff,quadratic_level,quadratic_curve,
    quadratic_center ha ht hj]

lemma of_law (ha : 0 < α) (ht : α < 1) (s : ℝ) {Y : ℕ → ℝ → ℝ}
    (law : ∀ b, 0 < b → Law α b Y) :
    Iterated (step (plateau α) (center α) Y s) (triangular s) := by
  refine ⟨_,?_,quadratic_limit ha ht s⟩
  filter_upwards [eventually_ge_atTop 2] with j hj
  have pos := (quadratic ha ht).center_pos hj
  rw [quadratic_center ha ht hj] at pos
  exact (((law _ (mul_pos pos (Real.exp_pos s))).1 j (by omega)).sub_const
    (plateau α (j-1))).div_const _

/-- Equation (7) for the actual sampled quadratic chirp and both minimum
state dimensions. H tends to infinity first. The direct tap is free. -/
theorem quadratic_iterated (ha : 0 < α) (ht : α < 1) (s : ℝ) (d : ℕ → ℂ) :
    Iterated (step (plateau α) (center α) (Counts.normalized α) s) (triangular s) ∧
    Iterated (step (plateau α) (center α) (generalFraction α d) s) (triangular s) ∧
    Iterated (step (plateau α) (center α) (linearFraction α d) s) (triangular s) :=
  ⟨of_law ha ht s (fun _ hb => (quadratic_chirp ha ht hb d).1),
    of_law ha ht s (fun _ hb => (quadratic_chirp ha ht hb d).2.1),
    of_law ha ht s (fun _ hb => (quadratic_chirp ha ht hb d).2.2)⟩

end Shape
end Chirp
#print axioms Chirp.Shape.quadratic_limit
#print axioms Chirp.Shape.of_law
#print axioms Chirp.Shape.quadratic_iterated
