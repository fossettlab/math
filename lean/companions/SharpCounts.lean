import PathDecision
import CutCounts

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
namespace Plan
open Forecast Expansion Paths
variable {α η : ℝ} {k H : ℕ} (P : Plan α k) {v : ℝ} {r : P.tiles}

def predicted (H : ℕ) (b : ℝ) : ℕ :=
  ∑ i : P.Slot H, prediction α (P.depth i.1) k (P.frequency H i) b

/-- One margin for every path and one horizon for the two comparisons.
The total is for the original direct sum with every carrier included. -/
theorem sharp_counts {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℕ in atTop,
      let t := b*eps H^(k+1)
      let N := P.pathCount H (fun _ => 0) t
      P.predicted H (b+C/H) ≤ N ∧ N ≤ P.predicted H (b-C/H) ∧
      ∀ i : P.Slot H, (P.depth i.1 = k → C/H < |W α k (P.frequency H i) - b|) →
        Fintype.card (active (P.path H (fun _ => 0) i) t) =
          prediction α (P.depth i.1) k (P.frequency H i) b := by
  obtain ⟨C,hc,p⟩ := P.uniform_sharp
  refine ⟨C,hc,?_⟩
  filter_upwards [p,P.ready,small_eventually hc hb] with H u h sm
  intro t N
  rw [(scales C h.1).1]
  have s (i : P.Slot H) := u i.1 _ (P.slot_in_tile h i)
  refine ⟨Finset.sum_le_sum (fun i _ => ((s i).sandwich sm k).1),
    Finset.sum_le_sum (fun i _ => ((s i).sandwich sm k).2),?_⟩
  intro i b
  exact (s i).exact_count sm k (fun e => by rw [e]; exact b e)

end Plan
end Rect
end Chirp
#print axioms Chirp.Rect.Plan.sharp_counts
