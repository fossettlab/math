import Exterior

open MeasureTheory Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
open Expansion

lemma all_rows (x : Lattice) : timeMask univ x = x := by
  apply lp.ext
  funext m
  exact indicator_of_mem (mem_univ _) _

namespace Edit
variable {U V : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [FiniteDimensional ℂ U] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {H p : ℕ} {C B : ℝ}

lemma chain {T M S : U →ₗ[ℂ] V} (h : Edit H p C (T-M)) (g : Edit H p B (M-S)) :
    Edit H p (C+B) (T-S) := by
  simpa only [sub_add_sub_cancel] using h.add g

lemma map_right {T M : U →ₗ[ℂ] V} (h : Edit H p C (T-M))
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (F : V →ₗ[ℂ] W) (f : ∀ v, ‖F v‖ ≤ ‖v‖) :
    Edit H p C (F.comp T - F.comp M) := by
  rw [← LinearMap.comp_sub]
  exact h.post F f

lemma row {T M : U →ₗ[ℂ] Lattice} (hc : 0 ≤ C)
    (e : RowEstimate T M (B*(Real.sqrt H+1)) (C/(H:ℝ)^p)) :
    Edit H p (max B C) (T-M) := by
  obtain ⟨E,r,b⟩ := e
  apply of_bounds hc B E r
  intro x
  simpa only [LinearMap.sub_apply,all_rows] using (b univ).2 x

end Edit

namespace Plan
variable {α l u : ℝ} {k p H : ℕ} (P : Plan α k) {c : ℝ → ℂ}

/-- First restore the packet on the input lattice. The polynomial
multiplier gain is paid here by doing one more order of localization. -/
theorem input_edit (R : ReturnBand α k c l u) (q : P.Key 0) (p : ℕ) :
    ∃ C : ℝ, ∀ H : ℕ, ∀ h : P.Ready H, Edit H p C
      ((P.fullCut c H).comp (P.piece h 0 q.1 q.2.val) -
        (crop α (-1) H).comp ((P.G.correctedOp R h.1).comp
          (P.packet h q.1 q.2.val).toLinearMap)) := by
  obtain ⟨B,hb,b⟩ := P.multiplier_bound R
  obtain ⟨C,e⟩ := P.inside_edit (.inl rfl : edge 0) q (Nat.succ_pos p)
  refine ⟨max C (B*C),fun H h => ?_⟩
  have g := ((e H h).grow (P.G.correctedOp R h.1) h.1 hb (b H h.1)).post
    (crop α (-1) H) (crop_norm _ _ _)
  have eq : (P.fullCut c H).comp (P.piece h 0 q.1 q.2.val) =
      (crop α (-1) H).comp ((P.G.correctedOp R h.1).comp
        ((timeMask (rows 0 H)).comp (P.packet h q.1 q.2.val).toLinearMap)) := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply,P.fullCut_apply R h.1,piece,LinearMap.comp_apply,inject_crop]
    rfl
  rw [eq,← LinearMap.comp_sub,← LinearMap.comp_sub]
  exact g

/-- A.2 and A.3 contribute only their explicit error at order k+2.
There is no subsequent multiplication of this error by the cut. -/
theorem packet_edit (R : ReturnBand α k c l u) (q : P.Key 0) :
    ∃ C : ℝ, ∀ H : ℕ, ∀ h : P.Ready H, Edit H (k+2) C
      ((P.G.correctedOp R h.1).comp (P.packet h q.1 q.2.val).toLinearMap -
        P.imageTerms h c q.1 q.2.val) := by
  have ha := P.key_allowed (.inl rfl : edge 0) q
  obtain ⟨C,hc,b⟩ := P.corrected q.1 ha R
  refine ⟨max 16 C,fun H h => ?_⟩
  apply Edit.row hc
  have eq := P.image_eq h q.1 ha c
  dsimp only at eq
  rw [eq]
  exact b H h

/-- Finite physical column relation for one group, with every shift
tested at the target. -/
theorem column_edit (R : ReturnBand α k c l u) (q : P.Key 0) :
    ∃ C : ℝ, ∀ H : ℕ, ∀ h : P.Ready H, Edit H (k+2) C
      ((P.fullCut c H).comp (P.piece h 0 q.1 q.2.val) - P.routed h c q.1 q.2.val) := by
  obtain ⟨A,f⟩ := P.input_edit R q (k+2)
  obtain ⟨B,g⟩ := P.packet_edit R q
  obtain ⟨C,d⟩ := P.exterior R q (by omega : 0 < k+2)
  refine ⟨A+B+C,fun H h => ?_⟩
  exact ((f H h).chain ((g H h).map_right _ (crop_norm α (-1) H))).chain (d H h)

end Plan

end Rect
end Chirp
#print axioms Chirp.Rect.Plan.input_edit
#print axioms Chirp.Rect.Plan.packet_edit
#print axioms Chirp.Rect.Plan.column_edit
