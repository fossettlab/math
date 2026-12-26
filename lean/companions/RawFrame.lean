import FrameLayout
import WindowEdit

open MeasureTheory Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
open Expansion

namespace Plan
variable {α η : ℝ} {k : ℕ} (P : Plan α k) {w : ℝ} {a : ℤ} {H p : ℕ}
  {l u : ℝ} {c : ℝ → ℂ}

/-- The same lattice packet for all uses of the key. No choice of
allowed-label proof or physical side enters the definition. -/
def packet (h : P.Ready H) (r : P.tiles) (a : ℤ) : P.Fiber H r →ₗᵢ[ℂ] Lattice := by
  letI : NeZero (P.L H r.val) := ⟨(h.2 _ r.property).ne'⟩
  exact Expansion.wave α H a ((P.base r.val.2).first H) (P.nodes H r.val)

lemma packet_eq (h : P.Ready H) (r : P.tiles) (ha : a ∈ P.allowed) :
    P.packet h r a = (P.sample h r a ha).map (phase_measurable α) := rfl

def piece (h : P.Ready H) (w : ℝ) (r : P.tiles) (a : ℤ) :
    P.Fiber H r →ₗ[ℂ] Window H :=
  (crop α w H).comp (P.packet h r a).toLinearMap

def raw (h : P.Ready H) (w : ℝ) (q : P.Key w) :
    P.Space H w →ₗ[ℂ] Window H :=
  (P.piece h w q.1 q.2.val).comp (P.block H w q)

def synthesis (h : P.Ready H) (w : ℝ) : P.Space H w →ₗ[ℂ] Window H :=
  ∑ q : P.Key w, P.raw h w q

/-- All physical columns survive their own cut to arbitrary order.
The estimate lives on the lattice for later composition. -/
theorem inside_edit (hw : edge w) (q : P.Key w) (hp : 0 < p) :
    ∃ C : ℝ, ∀ H : ℕ, ∀ h : P.Ready H,
      let V := (P.packet h q.1 q.2.val).toLinearMap
      Edit H p C ((timeMask (rows w H)).comp V - V) := by
  obtain ⟨C,b⟩ := P.window_edit q.1 (P.key_allowed hw q) hw hp
  refine ⟨C,fun H h => ?_⟩
  have e := b H h
  simp only [if_pos q.2.property] at e
  exact e

/-- After cropping, only the shifted labels in the destination path remain. -/
def retained (h : P.Ready H) (w : ℝ) (r : P.tiles) (a : ℤ) :
    P.Fiber H r →ₗ[ℂ] Window H :=
  if a ∈ indices α w r.val then P.piece h w r a else 0

theorem exterior_edit (hw : edge w) (r : P.tiles) (ha : a ∈ P.allowed) (hp : 0 < p) :
    ∃ C : ℝ, ∀ H : ℕ, ∀ h : P.Ready H,
      Edit H p C (P.piece h w r a - P.retained h w r a) := by
  obtain ⟨C,b⟩ := P.window_edit r ha hw hp
  refine ⟨C,fun H h => ?_⟩
  have e := (b H h).post (crop α w H) (crop_norm α w H)
  have eq : (crop α w H).comp ((timeMask (rows w H)).comp (P.packet h r a).toLinearMap -
      (if a ∈ indices α w r.val then (P.packet h r a).toLinearMap else 0)) =
      P.piece h w r a - P.retained h w r a := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply,LinearMap.sub_apply,map_sub,LinearMap.comp_apply,
      ← inject_crop α w,crop_inject,LinearMap.sub_apply]
    unfold retained
    by_cases m : a ∈ indices α w r.val
    · rw [if_pos m,if_pos m]; rfl
    rw [if_neg m,if_neg m,LinearMap.zero_apply,map_zero]
    rfl
  rw [← eq]
  exact e

end Plan

end Rect
end Chirp
#print axioms Chirp.Rect.Plan.packet_eq
#print axioms Chirp.Rect.Plan.inside_edit
#print axioms Chirp.Rect.Plan.exterior_edit
