import SharpCutCounts
import ReturnCounts

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast
open Rect Expansion

/-- Section 3 of the quadratic chirp proof. The tile depth is the last
common index m-1. The prescribed order is j = k+1. The family is fixed
before the correction, threshold and sample horizon are chosen. -/
theorem section_three {α η : ℝ} (ha : 0 < α) (ht : α < 1) (k : ℕ) (he : 0 < η) :
    ∃ P : Plan α k, P.Good η ∧ P.omitted < η ∧
      (∀ r : P.tiles, (indices α 0 r.val ∩ indices α (-1) r.val).card = P.depth r+1) ∧
      (∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℕ in atTop, ∀ r : P.tiles, ∀ v ∈ (P.part r.val.1).pts,
        Sharp (P.blockAt H (fun _ => 0) r v) (P.depth r) α v (eps H) C (P.G.forward H v)) ∧
      (∀ b : ℝ, 0 < b → ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℕ in atTop,
        let N := Fintype.card (active (sampled H (chirpTap α H)) (b*eps H^(k+1)))
        (P.predicted H (b+C/H):ℝ) < N + η*H ∧
        (N:ℝ) < P.predicted H (b-C/H) + η*H) ∧
      ∀ (c : ℝ → ℂ) (l u : ℝ), ReturnBand α k c l u →
        (∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℕ in atTop, ∀ r : P.tiles, ∀ v ∈ (P.part r.val.1).pts,
          Corrected (P.blockAt H c r v) (P.depth r) k α v (eps H) C (P.G.forward H v) (c v)) ∧
        (∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℕ in atTop,
          ∃ F : Window H →ₗ[ℂ] Window H,
            (finrank ℂ F.range:ℝ) < P.required H c + η*H ∧
            ‖(sampled H (correctedTap α k c H)-F).toContinuousLinearMap‖ ≤ C*eps H^(k+2)) := by
  obtain ⟨P,g⟩ := plan_exists ha ht k he
  refine ⟨P,g,P.coverage g,P.depth_eq,P.uniform_sharp,
    fun _ h => P.sharp_cut_counts g h,?_⟩
  intro c l u R
  refine ⟨?_,P.physical_approximation g R⟩
  obtain ⟨C,b,p⟩ := P.uniform_corrected R
  exact ⟨C,b,p.mono fun _ h r v m => (h r v m).1⟩

end Paths
end Chirp
#print axioms Chirp.Paths.section_three
