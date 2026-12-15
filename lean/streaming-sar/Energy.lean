import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Submodule

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

-- The stored forecast is P (SX + b), the true forecast is SY + b.
theorem one_step (P : Submodule ℂ V) (x y b : V) (S : V →ₗ[ℂ] V)
    (cost : ℝ) (shift : ‖S (x-y)‖^2 + cost = ‖x-y‖^2) :
    ‖(P.orthogonalProjectionOnto (S x+b) : V) - (S y+b)‖^2 + cost ≤
    ‖x-y‖^2 + ‖(S y+b) - (P.orthogonalProjectionOnto (S y+b) : V)‖^2 := by
  let z := S y+b
  let v : V := P.orthogonalProjectionOnto (S (x-y))
  let r : V := z - (P.orthogonalProjectionOnto z : V)
  have h : inner ℂ v r = 0 := by
    exact (P.sub_starProjection_mem_orthogonal z) v
      (P.orthogonalProjectionOnto (S (x-y))).property
  have eq : (P.orthogonalProjectionOnto (S x+b) : V) - (S y+b) = v-r := by
    have hh : S x+b = S (x-y) + z := by dsimp [z]; rw [map_sub]; abel
    rw [hh, map_add]
    dsimp [v,r,z]
    abel
  have le : ‖v‖ ≤ ‖S (x-y)‖ := by
    exact P.norm_orthogonalProjectionOnto_apply_le _
  rw [eq, norm_sub_sq (𝕜 := ℂ), h, map_zero, mul_zero, sub_zero]
  change ‖v‖^2 + ‖r‖^2 + cost ≤ ‖x-y‖^2 + ‖r‖^2
  linarith [pow_le_pow_left₀ (norm_nonneg _) le 2]

theorem forecast_budget (energy emitted residual : ℕ → ℝ)
    (init : energy 0 = 0) (positive : ∀ n, 0 ≤ energy n)
    (step : ∀ t, energy (t+1) + emitted t ≤ energy t + residual t)
    (n : ℕ) : ∑ t ∈ Finset.range n, emitted t ≤ ∑ t ∈ Finset.range n, residual t := by
  have aux (k : ℕ) : energy k + ∑ t ∈ Finset.range k, emitted t ≤
      ∑ t ∈ Finset.range k, residual t := by
    induction k with
    | zero => simp [init]
    | succ i ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith [step i]
  linarith [aux n, positive n]

#print axioms one_step
#print axioms forecast_budget
