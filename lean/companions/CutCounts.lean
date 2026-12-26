import ExteriorCouplings

open MeasureTheory Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
open Expansion
open Forecast

/-- A strict-threshold check of a completed decomposition. The same
rank term is used in both directions, including at threshold zero. -/
theorem compare_counts {U V X Y : Type}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
    (A : X →ₗ[ℂ] Y) (M : U →ₗ[ℂ] V) (P : U →ₗᵢ[ℂ] X) (Q : V →ₗᵢ[ℂ] Y)
    (K E : X →ₗ[ℂ] Y) {t δ r : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ δ)
    (eq : A = embedded P Q M + K + E) (rank : (finrank ℂ K.range:ℝ) < r)
    (small : ‖E.toContinuousLinearMap‖ ≤ δ) :
    (Fintype.card (active A (t+δ)):ℝ) < Fintype.card (active M t) + r ∧
    (Fintype.card (active M (t+δ)):ℝ) < Fintype.card (active A t) + r := by
  have e (x) (hx : K x = 0) : ‖A x - embedded P Q M x‖ ≤ δ * ‖x‖ := by
    rw [eq,LinearMap.add_apply,LinearMap.add_apply,hx,add_zero,add_sub_cancel_left]
    exact (E.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right small (norm_nonneg _))
  have i := interlace A (embedded P Q M) K ht hd e
  have o := interlace (embedded P Q M) A K ht hd
    (fun x hx => by rw [norm_sub_rev]; exact e x hx)
  rw [embedded_count P Q M ht] at i
  rw [embedded_count P Q M (add_nonneg ht hd)] at o
  constructor
  · apply ((Nat.cast_le (α := ℝ)).mpr i).trans_lt
    rw [Nat.cast_add]
    exact add_lt_add_right rank _
  apply ((Nat.cast_le (α := ℝ)).mpr o).trans_lt
  rw [Nat.cast_add]
  exact add_lt_add_right rank _

namespace Plan
variable {α η l u : ℝ} {k : ℕ} (P : Plan α k) {c : ℝ → ℂ}

def pathCount (H : ℕ) (c : ℝ → ℂ) (t : ℝ) : ℕ :=
  ∑ s : P.Slot H, Fintype.card (active (P.path H c s) t)

lemma paths_count (H : ℕ) (c : ℝ → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    Fintype.card (active (P.paths H c) t) = P.pathCount H c t := by
  rw [P.direct_sum]
  exact pathSum_count (P.path H c) ht

/-- Direct application of A.1. For each sufficiently large H one
allowance works simultaneously at every nonnegative threshold. -/
theorem cut_counts (good : P.Good η) (R : ReturnBand α k c l u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ H : ℕ in atTop, ∀ t : ℝ, 0 ≤ t →
      let δ := C / (H:ℝ)^(k+2)
      let A := sampled H (correctedTap α k c H)
      (Fintype.card (active A (t+δ)):ℝ) < P.pathCount H c t + η*H ∧
      (P.pathCount H c (t+δ):ℝ) < Fintype.card (active A t) + η*H := by
  obtain ⟨C,hc,g⟩ := P.tight good R
  refine ⟨C,hc,?_⟩
  filter_upwards [g] with H a
  obtain ⟨_,X,Y,K,E,eq,r,e⟩ := a
  intro t ht δ A
  have hd : 0 ≤ δ := by unfold δ; positivity
  rw [← P.paths_count H c ht,← P.paths_count H c (add_nonneg ht hd)]
  exact compare_counts A _ X Y K E ht hd eq r e

end Plan

end Rect
end Chirp
#print axioms Chirp.Rect.compare_counts
#print axioms Chirp.Rect.Plan.paths_count
#print axioms Chirp.Rect.Plan.cut_counts
