import ColumnEstimate

open MeasureTheory Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
open Expansion

namespace Plan
variable {α η : ℝ} {k : ℕ} (P : Plan α k) {w : ℝ} {a : ℤ} {H p : ℕ}
  {l u : ℝ} {c : ℝ → ℂ}

def residual (h : P.Ready H) (c : ℝ → ℂ) (q : P.Key 0) :=
  ((P.fullCut c H).comp (P.piece h 0 q.1 q.2.val) - P.routed h c q.1 q.2.val).comp
    (P.block H 0 q)

lemma residual_sum (h : P.Ready H) (c : ℝ → ℂ) :
    (P.fullCut c H).comp (P.synthesis h 0) - (P.synthesis h (-1)).comp (P.paths H c) =
      ∑ q : P.Key 0, P.residual h c q := by
  rw [P.path_action]
  apply LinearMap.ext
  intro x
  rw [LinearMap.sub_apply,LinearMap.comp_apply,synthesis,LinearMap.sum_apply,
    map_sum,LinearMap.sum_apply,← Finset.sum_sub_distrib,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro q _
  rfl

/-- Before polar replacement, sum the column errors across the fixed
set of rectangle-label pairs, never across the growing set of slots. -/
theorem global_columns (R : ReturnBand α k c l u) :
    ∃ C : ℝ, ∀ H : ℕ, ∀ h : P.Ready H, Edit H (k+2) C
      ((P.fullCut c H).comp (P.synthesis h 0) - (P.synthesis h (-1)).comp (P.paths H c)) := by
  choose C b using P.column_edit R
  refine ⟨∑ q, C q,fun H h => ?_⟩
  rw [P.residual_sum]
  exact Edit.sum Finset.univ C (P.residual h c) fun q _ =>
    (b q H h).restrict (P.block H 0 q) (P.block_norm q)

end Plan

end Rect
end Chirp
#print axioms Chirp.Rect.Plan.residual_sum
#print axioms Chirp.Rect.Plan.global_columns
