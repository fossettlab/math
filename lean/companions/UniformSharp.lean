import SharpSpectrum

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
namespace Plan
open Forecast Expansion Paths
variable {α η : ℝ} {k H : ℕ} (P : Plan α k) {v : ℝ} {r : P.tiles}

/-- Uniform sharp singular values on every frequency of every retained
rectangle. The same constants work before and after carrier sampling. -/
theorem uniform_sharp :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℕ in atTop, ∀ r : P.tiles, ∀ v ∈ (P.part r.val.1).pts,
      Sharp (P.blockAt H (fun _ => 0) r v) (P.depth r) α v (eps H) C (P.G.forward H v) := by
  obtain ⟨B,_,p⟩ := P.uniform_point
  obtain ⟨C,b,u⟩ := uniform_cost fun r : P.tiles =>
    sharpCost (P.depth r) α B
  refine ⟨C,b,?_⟩
  filter_upwards [p] with H h
  intro r v m
  simpa only [blockAt,scaled,mul_zero] using (h r v m).sharp k (u r)

/-- Exact A.4 paths, with every exterior singular value included. -/
theorem sampled_sharp :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℕ in atTop, ∀ i : P.Slot H,
      let v := P.frequency H i
      let n := P.depth i.1
      let A := P.path H (fun _ => 0) i
      (∀ a : ℕ, a < n → |A.singularValues a - ‖P.G.forward H v‖| ≤ C * eps H) ∧
      |A.singularValues n / (eps H ^ (n+1) * W α n v) - 1| ≤ C / H ∧
      finrank ℂ A.range = n+1 ∧
      (∀ a : ℕ, n < a → A.singularValues a = 0) := by
  obtain ⟨C,hc,p⟩ := P.uniform_sharp
  refine ⟨C,hc,?_⟩
  have small : ∀ᶠ H : ℕ in atTop, C*eps H^2 < 1 := by
    have b := (eps_limit.pow 2).const_mul C
    simpa using b.eventually (gt_mem_nhds (by simp : C*(0:ℝ)^2 < 1))
  filter_upwards [p,P.ready,small] with H t h s
  intro i v n A
  have b := t i.1 v (P.slot_in_tile h i)
  rw [(scales C h.1).1]
  exact ⟨b.strong,b.relative,b.rank (eps_pos h.1) (zero_lt_one.trans_le hc) s,b.tail⟩

end Plan
end Rect
end Chirp
#print axioms Chirp.Rect.Plan.uniform_sharp
#print axioms Chirp.Rect.Plan.sampled_sharp
