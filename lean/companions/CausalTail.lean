import Stream

open Set Filter Topology
noncomputable section
namespace Chirp
namespace Causal
open Dilation
variable {S : Type} {d H : ℕ} {h : ℕ → ℂ} {τ : ℝ}
variable {F : ℕ → S → ℂ → S} {s : S} {O : ℕ → S → ℂ → ℂ}

/-- Equivalence of the sample specification with a full infinite sum.
Explicit summability rules out a default value for a divergent series.
This step applies even to nonlinear and time-dependent transitions. -/
theorem accurate_iff_tail :
    Accurate d H h τ F s O ↔
      ∀ (N : ℕ) (x : ℕ → ℂ),
        let y := input N x
        let err := fun t => ‖Dilation.sample d N H h x t - O t (run F s y t) (y t)‖^2
        Summable err ∧ ∑' t, err t ≤ τ^2 * ∑ i ∈ Finset.range N, ‖x i‖^2 := by
  constructor
  · intro ok N x
    let y := input N x
    let err := fun t => ‖Dilation.sample d N H h x t - O t (run F s y t) (y t)‖^2
    have p : ∀ t, 0 ≤ err t := fun _ => sq_nonneg _
    have a (M : ℕ) :
        ∑ t ∈ Finset.range M, err t ≤ τ^2 * ∑ i ∈ Finset.range N, ‖x i‖^2 := by
      refine le_trans ?_ (ok N (M+N+d*H+1) x (by omega) (by omega))
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun t _ _ => p t
    exact ⟨summable_of_sum_range_le p a,Real.tsum_le_of_sum_range_le p a⟩
  intro ok N M x _ _
  obtain ⟨a,b⟩ := ok N x
  exact (a.sum_le_tsum (Finset.range M) (fun _ _ => sq_nonneg _)).trans b

end Causal
end Chirp
#print axioms Chirp.Causal.accurate_iff_tail
