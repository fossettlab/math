import WindowGram

open MeasureTheory Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
open Expansion

namespace Plan
variable {α η : ℝ} {k : ℕ} (P : Plan α k) {w : ℝ} {a : ℤ} {H p : ℕ}
  {l u : ℝ} {c : ℝ → ℂ}

def defect (h : P.Ready H) (w : ℝ) (s t : P.Key w) :=
  (LinearMap.adjoint (P.raw h w s)).comp (P.raw h w t) -
    if s = t then P.baseline H w s else 0

theorem pair_edit (hw : edge w) (s t : P.Key w) (hp : 0 < p) :
    ∃ C : ℝ, ∀ H : ℕ, ∀ h : P.Ready H, Edit H p C (P.defect h w s t) := by
  obtain ⟨C,b⟩ := P.window_gram hw s t hp
  by_cases e : s = t
  · subst t
    refine ⟨C,fun H h => ?_⟩
    rw [defect,if_pos rfl,← P.diagonal h]
    exact b H h
  obtain ⟨D,d⟩ := P.off_diagonal hw e hp
  refine ⟨C+D,fun H h => ?_⟩
  have r := (b H h).add (d H h)
  rw [sub_add_cancel] at r
  rw [defect,if_neg e,sub_zero]
  exact r

/-- Both complete physical synthesis maps have the required Gram
estimate. The summation indices are fixed before taking H to infinity. -/
theorem global_gram (hw : edge w) (hp : 0 < p) :
    ∃ C : ℝ, ∀ H : ℕ, ∀ h : P.Ready H, Edit H p C
      ((LinearMap.adjoint (P.synthesis h w)).comp (P.synthesis h w) - LinearMap.id) := by
  choose C b using fun s t : P.Key w => P.pair_edit hw s t hp
  refine ⟨∑ s, ∑ t, C s t,fun H h => ?_⟩
  rw [synthesis,gram_sum (P.raw h w) (P.baseline H w) P.baseline_inner]
  exact Edit.sum Finset.univ (fun s => ∑ t, C s t) (fun s => ∑ t, P.defect h w s t)
    (fun s _ => Edit.sum Finset.univ (C s) (P.defect h w s) (fun t _ => b s t H h))

end Plan

end Rect
end Chirp
#print axioms Chirp.Rect.Plan.pair_edit
#print axioms Chirp.Rect.Plan.global_gram
