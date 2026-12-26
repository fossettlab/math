import CountDeficit
import SharpCounts

open Module MeasureTheory Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Counts
open Forecast Rect Expansion Paths
variable {α b L η : ℝ} {k H : ℕ} (P : Plan α k) {g : ℝ → ℝ} {v y : ℝ} {r : Tile}

def scoreSum (g : ℝ → ℝ) (H : ℕ) :=
  ∑ i : P.Slot H, score k (P.depth i.1) (g (P.frequency H i))

lemma scoreSum_eq (g : ℝ → ℝ) (H : ℕ) :
    scoreSum P g H = ∑ r ∈ P.tiles, ∑ j ∈ P.nodes H r,
      tileScore α k g r ((j.val:ℝ)/P.L H r) := by
  unfold scoreSum Plan.Slot
  rw [Fintype.sum_sigma]
  refine Eq.trans ?_ (Finset.sum_coe_sort P.tiles fun r =>
    ∑ j ∈ P.nodes H r, tileScore α k g r ((j.val:ℝ)/P.L H r))
  apply Finset.sum_congr rfl
  intro r _
  exact Finset.sum_coe_sort (P.nodes H r.val) fun j =>
    tileScore α k g r.val ((j.val:ℝ)/P.L H r.val)

/-- Rectangle density for a test, retaining every sampled node. -/
theorem score_limit (u : Rule α k g L) :
    Tendsto (fun H : ℕ => scoreSum P g H / H) atTop (𝓝 (retainedMass P g)) := by
  simp_rw [scoreSum_eq]
  exact P.density_sum (Finset.Subset.refl P.tiles) (tileScore α k g)
    (fun r hr => u.score_test (part_inside P hr) (tileDepth α r))

theorem predicted_limit (hb : 0 < b) :
    Tendsto (fun H : ℕ => (P.predicted H b:ℝ) / H) atTop
      (𝓝 (retainedMass P (test α k b))) := by
  apply (score_limit P (strict_rule α k hb)).congr'
  filter_upwards [P.ready] with H h
  simp only [scoreSum,Plan.predicted,Nat.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hv := part_inside P i.1.property (P.slot_in_tile h i)
  exact (prediction_score hv α b k (P.depth i.1)).symm

theorem predicted_anti (H : ℕ) : Antitone (P.predicted H) := by
  intro x y h
  apply Finset.sum_le_sum
  intro i _
  unfold prediction
  split
  · rename_i a
    have z : P.depth i.1 < k ∨ (P.depth i.1 = k ∧ x < W α (P.depth i.1) (P.frequency H i)) :=
      a.imp_right fun t => ⟨t.1,h.trans_lt t.2⟩
    rw [if_pos z]
  split <;> omega

theorem depth_limit (Q : Plan α 0) :
    Tendsto (fun H : ℕ => (∑ i : Q.Slot H, (Q.depth i.1:ℝ)) / H) atTop
      (𝓝 (retainedMass Q (fun _ => 0))) := by
  simpa only [scoreSum,strong_score] using score_limit Q (zero_rule α 0)

end Counts
end Chirp
#print axioms Chirp.Counts.score_limit
#print axioms Chirp.Counts.predicted_limit
#print axioms Chirp.Counts.predicted_anti
#print axioms Chirp.Counts.depth_limit
