import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

open Finset

theorem shift_energy (M : ℕ) (x : Fin (M+1) → ℝ) :
    (∑ j : Fin M, x j.succ) + x 0 = ∑ j, x j := by
  rw [Fin.sum_univ_succ, add_comm]

theorem history_energy (N M : ℕ) (x : ℕ → ℝ) (hx : ∀ t, 0 ≤ x t) :
    (∑ t ∈ range N, ∑ j ∈ range M, if j ≤ t then x (t-j) else 0)
      ≤ (M : ℝ) * ∑ t ∈ range N, x t := by
  rw [sum_comm]
  calc
    _ ≤ ∑ _j ∈ range M, ∑ t ∈ range N, x t := by
      apply sum_le_sum
      intro j _
      rw [← sum_filter]
      let A := (range N).filter (fun t => j ≤ t)
      have inj : Set.InjOn (fun t : ℕ => t-j) (A : Set ℕ) := by
        intro a ha b hb he
        have h1 := (mem_filter.mp (show a ∈ A from ha)).2
        have h2 := (mem_filter.mp (show b ∈ A from hb)).2
        dsimp at he
        omega
      have sub : A.image (fun t => t-j) ⊆ range N := by
        intro k hk
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hk
        exact mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _)
          (mem_range.mp (mem_filter.mp ht).1))
      have h := sum_le_sum_of_subset_of_nonneg (f := x) sub (fun t _ _ => hx t)
      rw [sum_image inj] at h
      exact h
    _ = _ := by simp

#print axioms shift_energy
#print axioms history_energy
