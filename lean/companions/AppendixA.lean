import NormalizedCut
import ExteriorCouplings

open MeasureTheory Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
open Expansion
open scoped ContDiff

variable {α η : ℝ} {k : ℕ}

namespace Plan
variable (P : Plan α k)

/-- The stationary and endpoint factors in P.path, on the entire
retained bands. At derivative order zero the leading errors are
O(1/H) and O(√H/H²), respectively. -/
def UniformFactors : Prop :=
  (∀ H : ℝ, 0 < H → ∀ r : P.tiles, ∀ v ∈ (P.part r.val.1).pts,
    ContDiffAt ℝ ∞ (P.G.forward H) v ∧ ContDiffAt ℝ ∞ (chirpEndpoint α H (k+2)) v ∧
    (α ≤ v → P.G.forward H v = 0)) ∧
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 1 ≤ H → ∀ r : P.tiles, ∀ v ∈ (P.part r.val.1).pts,
    ‖iteratedDeriv n (P.G.forward H - leadingGain α) v‖ ≤ C/H ∧
    ‖iteratedDeriv n (fun w => chirpEndpoint α H (k+2) w - endpointLead w / Real.sqrt H) v‖
      ≤ C*Real.sqrt H/H^2 ∧
    ‖iteratedDeriv n (P.G.forward H) v‖ ≤ C ∧
    ‖iteratedDeriv n (chirpEndpoint α H (k+2)) v‖ ≤ C/Real.sqrt H

theorem uniform_factors : P.UniformFactors := by
  obtain ⟨s,b⟩ := quadratic_factors P.G.active P.G.hr P.G.below P.G.hu (k+2)
  constructor
  · intro H h r v m
    obtain ⟨fg,fd⟩ := s H h v (P.tile_region r m)
    exact ⟨fg,fd,fun hv => if_neg (not_lt.mpr hv)⟩
  intro n
  obtain ⟨C,hc,t⟩ := b n
  exact ⟨C,hc,fun H h r v m => t H h v (P.tile_region r m)⟩

end Plan

/-- The path reduction theorem in the conventions of Appendix A.
The rectangles and slow factors are fixed before c and H are chosen.
Path entries are given by path_entry, also for exterior labels.
The input to the direct sum is in carrier order. -/
theorem appendix_A (ha : 0 < α) (ht : α < 1) (k : ℕ) (he : 0 < η) :
    ∃ P : Plan α k, P.Good η ∧
      (∀ r ∈ P.tiles, ∀ s ∈ P.tiles, r ≠ s → Disjoint (P.box r) (P.box s)) ∧
      (∀ r ∈ P.tiles, ∀ v y : ℝ, (v,y) ∈ P.box r →
        v ∈ Ioo (0:ℝ) 1 ∧ y ∈ Ioo 0 (speedAt α v) ∧
        labels 0 (speedAt α v) y = indices α 0 r ∧
        labels (-1) (speedAt α v) y = indices α (-1) r) ∧
      P.omitted < η ∧ P.UniformFactors ∧
      (∀ r ∈ P.tiles, ∀ f : ℝ → ℝ, (P.part r.1).Test f →
        Tendsto (fun H : ℕ => (∑ j ∈ P.nodes H r, f ((j.val:ℝ)/P.L H r)) / H) atTop
          (𝓝 ((P.base r.2).len * ∫ v in (P.part r.1).pts, f v))) ∧
      ∀ (c : ℝ → ℂ) (l u : ℝ), ReturnBand α k c l u →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ H : ℕ in atTop, P.Ready H ∧
        ∃ (X : P.Space H 0 →ₗᵢ[ℂ] Window H) (Y : P.Space H (-1) →ₗᵢ[ℂ] Window H)
          (K E : Window H →ₗ[ℂ] Window H),
          sampled H (normalizedTap α k c H) =
            Y.toLinearMap.comp ((pathSum (P.path H c)).comp (LinearMap.adjoint X.toLinearMap))
              + K + E ∧
          (finrank ℂ K.range:ℝ) ≤ η*H + C*Real.sqrt H ∧
          ‖E.toContinuousLinearMap‖ ≤ C*(1/Real.sqrt H)^(k+2) := by
  obtain ⟨P,g,disj,labels,_,o,_⟩ := guarded_rectangles ha ht k he
  refine ⟨P,g,disj,labels,o,P.uniform_factors,fun _ m _ => P.density m,?_⟩
  intro c l u R
  obtain ⟨C,hc,t⟩ := P.paper_bounds g R
  refine ⟨C,hc,?_⟩
  filter_upwards [t] with H d
  obtain ⟨h,X,Y,K,E,eq,r,e⟩ := d
  refine ⟨h,(twist α 0 H).comp X,(twist α (-1) H).comp Y,rotateCut α K,rotateCut α E,
    ?_,(Nat.cast_le.mpr (rotate_rank α K)).trans r,(rotate_norm α E).trans e⟩
  rw [rotate_sampled,eq,rotate_add,rotate_add,rotate_embedded]
  rfl

end Rect
end Chirp
#print axioms Chirp.Rect.Plan.uniform_factors
#print axioms Chirp.Rect.appendix_A
