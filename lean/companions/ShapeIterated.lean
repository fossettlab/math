import ShapeLimit
import ShapeSymbols

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Shape

open Schedule

/-- The inner limit exists for every sufficiently large order j.
No uniformity in the horizon H is implicit in this definition. -/
def Iterated (y : ℕ → ℕ → ℝ) (l : ℝ) : Prop :=
  ∃ r : ℕ → ℝ, (∀ᶠ j in atTop, Tendsto (y j) atTop (𝓝 (r j))) ∧
    Tendsto r atTop (𝓝 l)

/-- Y is already divided by H. Subtract the preceding plateau and
divide by the whole step height, then take H to infinity first. -/
def step (P B : ℕ → ℝ) (Y : ℕ → ℝ → ℝ) (s : ℝ) (j H : ℕ) :=
  (Y H (B j * Real.exp s * (H:ℝ)^(-((j:ℝ)/2))) - P (j-1)) / (P j - P (j-1))

namespace Sweep
variable (S : Sweep)

theorem paper_limit (s : ℝ) :
    Tendsto (fun j : ℕ => (S.F j (S.B j * Real.exp s) - level S.delay (j-1)) /
      (level S.delay j - level S.delay (j-1))) atTop (𝓝 (triangular s)) := by
  apply (S.strict_limit s).congr'
  filter_upwards [eventually_ge_atTop 2] with j hj
  rw [S.B_eq hj,S.F_eq (by omega)]
  rfl

theorem paper_weak_limit (s : ℝ) :
    Tendsto (fun j : ℕ => (S.Fweak j (S.B j * Real.exp s) - level S.delay (j-1)) /
      (level S.delay j - level S.delay (j-1))) atTop (𝓝 (triangular s)) := by
  apply (S.weak_limit s).congr'
  filter_upwards [eventually_ge_atTop 2] with j hj
  rw [S.B_eq hj,S.Fweak_eq (by omega)]
  rfl

theorem transfer (s : ℝ) (Y : ℕ → ℝ → ℝ)
    (inner : ∀ᶠ j : ℕ in atTop, ∀ b : ℝ, 0 < b →
      Tendsto (fun H : ℕ => Y H (b * (H:ℝ)^(-((j:ℝ)/2)))) atTop (𝓝 (S.F j b))) :
    Iterated (step (level S.delay) S.B Y s) (triangular s) := by
  refine ⟨_,?_,S.paper_limit s⟩
  filter_upwards [inner,eventually_ge_atTop 2] with j h hj
  have pos : 0 < S.B j := (S.B_eq hj).symm ▸ S.center_pos hj
  exact ((h _ (mul_pos pos (Real.exp_pos s))).sub_const (level S.delay (j-1))).div_const _

end Sweep

end Shape
end Chirp
#print axioms Chirp.Shape.Sweep.paper_limit
#print axioms Chirp.Shape.Sweep.paper_weak_limit
#print axioms Chirp.Shape.Sweep.transfer
