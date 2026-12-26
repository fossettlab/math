import ReturnDecision
import UniformReturn

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
namespace Plan
open Forecast Expansion Paths
variable {α η : ℝ} {k H : ℕ} (P : Plan α k) {v : ℝ} {r : P.tiles}

/-- One tie margin across all corrected slots. The extra dimension
at m = j is tested against the *signed* residual from (5). -/
theorem corrected_counts {b l u : ℝ} {c : ℝ → ℂ} (hb : 0 < b)
    (R : ReturnBand α k c l u) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℕ in atTop, ∀ i : P.Slot H,
      let v := P.frequency H i
      let n := P.depth i.1
      let a := ‖criticalTerm α v k (c v)‖
      (n = k → C*eps H < |a-b|) →
        Fintype.card (active (P.path H c i) (b*eps H^(k+1))) =
          if n < k ∨ (n = k ∧ b < a) then n+1 else n := by
  obtain ⟨C,hc,p⟩ := P.sampled_corrected R
  refine ⟨C,hc,?_⟩
  filter_upwards [p,small_eventually hc hb] with H t sm
  exact fun i => (t i).1.exact_count sm

end Plan
end Rect
end Chirp
#print axioms Chirp.Rect.Plan.corrected_counts
