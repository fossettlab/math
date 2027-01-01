import PathRouting

open MeasureTheory Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
open Expansion

namespace Plan
variable {α η : ℝ} {k : ℕ} (P : Plan α k) {w : ℝ} {a : ℤ} {H p : ℕ}
  {l u : ℝ} {c : ℝ → ℂ}

/-- All three output packets, before applying the physical row restriction. -/
def imageTerms (h : P.Ready H) (c : ℝ → ℂ) (r : P.tiles) (a : ℤ) :=
  (P.packet h r (a+1)).toLinearMap.comp (P.mult h r (P.G.forward H)) +
  (P.packet h r a).toLinearMap.comp (P.mult h r (chirpEndpoint α H (k+2))) +
  (P.packet h r (a-k)).toLinearMap.comp (P.mult h r (scaled H k c))

lemma image_eq (h : P.Ready H) (r : P.tiles) (ha : a ∈ P.allowed) (c : ℝ → ℂ) :
    let s := P.sample h r a ha
    P.imageTerms h c r a = P.G.threeSteps (k+2) H k c a s.a s.J := by
  intro s
  apply LinearMap.ext
  intro x
  rw [imageTerms,LinearMap.add_apply,LinearMap.comp_apply,
    P.mult_return,map_smul]
  rfl

/-- If a target label is absent its whole packet can be removed to the
prescribed precision, including its interaction with exterior inputs. -/
theorem shift_edit (r : P.tiles) (ha : a ∈ P.allowed) (hp : 0 < p)
    (f : ℕ → ℝ → ℂ) {B : ℝ} (hb : 0 ≤ B)
    (b : ∀ H, P.Ready H → ∀ i : P.Slot H, ‖f H (P.frequency H i)‖ ≤ B) :
    ∃ C : ℝ, ∀ H : ℕ, ∀ h : P.Ready H, Edit H p C
      ((P.piece h (-1) r a).comp (P.mult h r (f H)) - P.route h r a (f H)) := by
  obtain ⟨C,d⟩ := P.exterior_edit (.inr rfl : edge (-1)) r ha hp
  refine ⟨max C (C*B),fun H h => ?_⟩
  have z := (d H h).pre (P.mult h r (f H)) hb (P.mult_gain h r _ hb (b H h))
  rw [LinearMap.sub_comp] at z
  exact z

/-- Every input label is included. In particular there is no assumption
that the input lies in the output window. -/
theorem exterior (R : ReturnBand α k c l u) (q : P.Key 0) (hp : 0 < p) :
    ∃ C : ℝ, ∀ H : ℕ, ∀ h : P.Ready H, Edit H p C
      ((crop α (-1) H).comp (P.imageTerms h c q.1 q.2.val) -
        P.routed h c q.1 q.2.val) := by
  obtain ⟨ha,hf,hr⟩ := P.label_guards q.1.property (.inl rfl : edge 0) q.2.property
  obtain ⟨B,hb,b⟩ := P.node_bounds R
  have step (H : ℕ) (h : P.Ready H) (i : P.Slot H) :
      ‖P.G.forward H (P.frequency H i)‖ ≤ B ∧
      ‖chirpEndpoint α H (k+2) (P.frequency H i)‖ ≤ B ∧
      ‖scaled H k c (P.frequency H i)‖ ≤ B := by
    have e := b H h i
    dsimp only at e
    have x := norm_nonneg (P.G.forward H (P.frequency H i))
    have y := norm_nonneg (chirpEndpoint α H (k+2) (P.frequency H i))
    have z := norm_nonneg (scaled H k c (P.frequency H i))
    exact ⟨by linarith,by linarith,by linarith⟩
  obtain ⟨A,f⟩ := P.shift_edit q.1 hf hp (fun H => P.G.forward H) hb
    (fun H h i => (step H h i).1)
  obtain ⟨D,d⟩ := P.shift_edit q.1 ha hp (fun H => chirpEndpoint α H (k+2)) hb
    (fun H h i => (step H h i).2.1)
  obtain ⟨E,e⟩ := P.shift_edit q.1 hr hp (fun H => scaled H k c) hb
    (fun H h i => (step H h i).2.2)
  refine ⟨A+D+E,fun H h => ?_⟩
  have t := ((f H h).add (d H h)).add (e H h)
  rw [← add_sub_add_comm,← add_sub_add_comm] at t
  rw [imageTerms,routed,LinearMap.comp_add,LinearMap.comp_add]
  exact t

end Plan

end Rect
end Chirp
#print axioms Chirp.Rect.Plan.image_eq
#print axioms Chirp.Rect.Plan.shift_edit
#print axioms Chirp.Rect.Plan.exterior
