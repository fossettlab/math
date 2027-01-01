import GramTools
import RawFrame

open MeasureTheory Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
open Expansion

namespace Plan
variable {α η : ℝ} {k : ℕ} (P : Plan α k) {w : ℝ} {a : ℤ} {H p : ℕ}
  {l u : ℝ} {c : ℝ → ℂ}

def whole (h : P.Ready H) (w : ℝ) (q : P.Key w) :
    P.Space H w →ₗ[ℂ] Lattice :=
  (P.packet h q.1 q.2.val).toLinearMap.comp (P.block H w q)

lemma whole_norm (h : P.Ready H) (q : P.Key w) (x : P.Space H w) :
    ‖P.whole h w q x‖ ≤ ‖x‖ := by
  change ‖P.packet h q.1 q.2.val (P.block H w q x)‖ ≤ _
  rw [LinearIsometry.norm_map]
  exact P.block_norm _ _

def wholeGram (h : P.Ready H) (w : ℝ) (s t : P.Key w) :=
  (ContinuousLinearMap.adjoint (P.whole h w s).toContinuousLinearMap).toLinearMap.comp
    (P.whole h w t)

lemma whole_inner (h : P.Ready H) (s t : P.Key w) (x y : P.Space H w) :
    ⟪x,P.wholeGram h w s t y⟫_ℂ = ⟪P.whole h w s x,P.whole h w t y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right (P.whole h w s).toContinuousLinearMap x
    (P.whole h w t y)

def baseline (H : ℕ) (w : ℝ) (q : P.Key w) :=
  (LinearMap.adjoint (P.block H w q)).comp (P.block H w q)

lemma baseline_inner (x y : P.Space H w) :
    (∑ q : P.Key w, ⟪x,P.baseline H w q y⟫_ℂ) = ⟪x,y⟫_ℂ := by
  simp only [baseline,LinearMap.comp_apply,LinearMap.adjoint_inner_right]
  exact P.block_inner x y

theorem diagonal (h : P.Ready H) (q : P.Key w) :
    P.wholeGram h w q q = P.baseline H w q := by
  apply LinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [P.whole_inner,baseline,LinearMap.comp_apply,LinearMap.adjoint_inner_right]
  exact (P.packet h q.1 q.2.val).inner_map_map (P.block H w q x) (P.block H w q y)

/-- Compressing the Gram matrix inserts just one time projection.
Only the right-hand packet needs a position edit. -/
theorem window_gram (hw : edge w) (s t : P.Key w) (hp : 0 < p) :
    ∃ C : ℝ, ∀ H : ℕ, ∀ h : P.Ready H, Edit H p C
      ((LinearMap.adjoint (P.raw h w s)).comp (P.raw h w t) - P.wholeGram h w s t) := by
  obtain ⟨C,b⟩ := P.inside_edit hw t hp
  refine ⟨C,fun H h => ?_⟩
  apply (b H h).pair (P.whole h w s) (P.block H w t) (P.whole_norm h s) (P.block_norm t)
  intro x y
  rw [LinearMap.sub_apply,inner_sub_right,LinearMap.comp_apply,LinearMap.adjoint_inner_right,
    P.whole_inner]
  change ⟪crop α w H (P.whole h w s x),crop α w H (P.whole h w t y)⟫_ℂ -
    ⟪P.whole h w s x,P.whole h w t y⟫_ℂ = _
  rw [cropped_inner,← inner_sub_right]
  rfl

theorem off_diagonal (hw : edge w) {s t : P.Key w} (ne : s ≠ t) (hp : 0 < p) :
    ∃ C : ℝ, ∀ H : ℕ, ∀ h : P.Ready H, Edit H p C (P.wholeGram h w s t) := by
  have hs := P.key_allowed hw s
  have ht := P.key_allowed hw t
  obtain ⟨C,hc,b⟩ := P.cross s.1 t.1 hs ht (P.key_ne ne) hp
  refine ⟨max 8 C,fun H h => ?_⟩
  let u := P.sample h s.1 s.2.val hs
  let v := P.sample h t.1 t.2.val ht
  have est : Edit H p (max 8 C) (GroupData.gramMap (phase_measurable α) u v) := by
    obtain ⟨R,E,e,r,g⟩ := b H h
    apply Edit.of_bounds hc 8 R r
    intro x
    change ‖GroupData.gramMap (phase_measurable α) (P.sample h s.1 s.2.val hs)
      (P.sample h t.1 t.2.val ht) x - R x‖ ≤ _
    rw [e,LinearMap.add_apply,add_sub_cancel_left]
    exact g x
  apply est.pair (P.block H w s) (P.block H w t) (P.block_norm s) (P.block_norm t)
  intro x y
  rw [P.whole_inner]
  exact (ContinuousLinearMap.adjoint_inner_right (u.map (phase_measurable α)).toContinuousLinearMap
    (P.block H w s x) (v.map (phase_measurable α) (P.block H w t y))).symm

end Plan

end Rect
end Chirp
#print axioms Chirp.Rect.Plan.diagonal
#print axioms Chirp.Rect.Plan.window_gram
#print axioms Chirp.Rect.Plan.off_diagonal
