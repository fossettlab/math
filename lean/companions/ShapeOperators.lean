import ShapeIterated
import ScheduleFilter

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Shape

open Schedule
namespace Sweep
variable (S : Sweep)

open Schedule.FIR

/-- Only the two outer inequalities of (2) are used. In particular, there
is no assumption about ties at any of the early transitions. -/
theorem iterated {h : ℕ → ℕ → ℂ} (pad : ∀ H i, H < i → h H i = 0)
    (lower : ∀ j : ℕ, 1 ≤ j → ∀ b : ℝ, 0 < b →
      S.F j b ≤ liminf (fun H : ℕ => cut h H (b * (H:ℝ)^(-((j:ℝ)/2)))) atTop)
    (upper : ∀ j : ℕ, 1 ≤ j → ∀ b : ℝ, 0 < b →
      limsup (fun H : ℕ => linear h H (b * (H:ℝ)^(-((j:ℝ)/2)))) atTop ≤ S.Fweak j b)
    (s : ℝ) :
    Iterated (step (level S.delay) S.B (cut h) s) (triangular s) ∧
    Iterated (step (level S.delay) S.B (memory h) s) (triangular s) ∧
    Iterated (step (level S.delay) S.B (linear h) s) (triangular s) := by
  have between (Y : ℕ → ℝ → ℝ)
      (mid : ∀ H t, 0 ≤ t → cut h H t ≤ Y H t ∧ Y H t ≤ linear h H t) :
      Iterated (step (level S.delay) S.B Y s) (triangular s) := by
    apply S.transfer
    filter_upwards [S.eventual_agreement,eventually_ge_atTop 1] with j agree hj b hb
    have eq : S.Fweak j b = S.F j b := by rw [S.Fweak_eq hj,S.F_eq hj,agree b]
    apply tendsto_order.mpr
    constructor
    · intro x hx
      have lb := eventually_lt_of_lt_liminf (hx.trans_le (lower j hj b hb))
        (isBoundedUnder_of_eventually_ge (a := 0)
          (Eventually.of_forall fun _ => by unfold cut; positivity))
      filter_upwards [lb] with H hn
      exact hn.trans_le (mid H _ (by positivity)).1
    intro x hx
    have ub := eventually_lt_of_limsup_lt ((upper j hj b hb).trans_lt (eq.trans_lt hx))
      (isBoundedUnder_of_eventually_le (Eventually.of_forall fun H => cap h H _))
    filter_upwards [ub] with H hn
    exact (mid H _ (by positivity)).2.trans_lt hn
  have m (H t) (ht : 0 ≤ t) := sandwich (pad H) ht
  exact ⟨between _ (fun H t ht => ⟨le_rfl,(m H t ht).1.trans (m H t ht).2⟩),
    between _ m,between _ (fun H t ht => ⟨(m H t ht).1.trans (m H t ht).2,le_rfl⟩)⟩

end Sweep

end Shape
end Chirp
#print axioms Chirp.Shape.Sweep.iterated
