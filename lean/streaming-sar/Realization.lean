import FiniteBound

open Finset Module

section Lower
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- On any high-gain subspace, a linear encoder followed by an arbitrary
decoder must be injective. X is the subspace with its inherited norm. -/
theorem linear_memory_lower [FiniteDimensional ℂ Z] (J : X →ₗ[ℂ] Y) (E : X →ₗ[ℂ] Z) (D : Z → Y)
    (τ : ℝ) (gain : ∀ x : X, x ≠ 0 → τ * ‖x‖ < ‖J x‖)
    (ok : ∀ x, ‖J x - D (E x)‖ ≤ τ * ‖x‖) :
    finrank ℂ X ≤ finrank ℂ Z := by
  apply LinearMap.finrank_le_finrank_of_injective (f := E)
  intro a b hab
  by_contra h
  have zero : E (a - b) = 0 := by rw [map_sub, hab, sub_self]
  have left := ok (a - b)
  have right := ok (-(a - b))
  rw [zero] at left
  rw [map_neg, map_neg, zero, neg_zero, norm_neg] at right
  exact opposite_forecasts _ _ _ (gain _ (sub_ne_zero.mpr h)) left right

/-- Continuous case, conditional on the antipodal coincidence theorem on X. -/
theorem continuous_memory_lower (J : X →ₗ[ℂ] Y) (E : X → Z) (D : Z → Y)
    (τ : ℝ) (gain : ∀ x : X, ‖x‖ = 1 → τ < ‖J x‖)
    (ok : ∀ x, ‖x‖ = 1 → ‖J x - D (E x)‖ ≤ τ)
    (cont : Continuous E)
    (bu : finrank ℂ Z < finrank ℂ X → ∀ f : X → Z, Continuous f →
      ∃ x, ‖x‖ = 1 ∧ f x = f (-x)) :
    finrank ℂ X ≤ finrank ℂ Z := by
  by_contra! h
  obtain ⟨x, hx, both⟩ := bu h E cont
  have right := ok (-x) (by rw [norm_neg, hx])
  rw [map_neg, ← both] at right
  exact opposite_forecasts _ _ _ (gain x hx) (ok x hx) right
end Lower

/-- The actual projected recurrence realizes the finite-horizon bound for
any sequence of subspaces satisfying the local residual estimate. -/
theorem projected_recurrence {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (P : ℕ → Submodule ℂ V) (S : V →ₗ[ℂ] V)
    (x y b : ℕ → V) (cost : V → ℝ) (input : ℕ → ℝ)
    (M N : ℕ) (cutoff τ : ℝ)
    (init : x 0 = y 0) (pin : ∀ t, 0 ≤ input t)
    (shift : ∀ v, ‖S v‖^2 + cost v = ‖v‖^2)
    (exactStep : ∀ t, y (t+1) = S (y t) + b t)
    (approxStep : ∀ t, x (t+1) = ((P t).orthogonalProjectionOnto (S (x t) + b t) : V))
    (tailBound : ∀ t, ‖y (t+1) - ((P t).orthogonalProjectionOnto (y (t+1)) : V)‖^2 ≤
        cutoff^2 * ∑ j ∈ range M, if j ≤ t then input (t-j) else 0)
    (budget : cutoff^2 * M ≤ τ^2) :
    ∑ t ∈ range N, cost (x t - y t) ≤ τ^2 * ∑ t ∈ range N, input t := by
  refine finite_stream_error (fun t => ‖x t - y t‖^2) _ _ input M N cutoff τ
    (by simp [init]) (fun _ => sq_nonneg _) pin ?_ tailBound budget
  intro t
  simp only [approxStep t, exactStep t]
  exact one_step (P t) (x t) (y t) (b t) S _ (shift _)

#print axioms linear_memory_lower
#print axioms continuous_memory_lower
#print axioms projected_recurrence
