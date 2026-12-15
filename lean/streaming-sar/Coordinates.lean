import Realization
import Mathlib.LinearAlgebra.Dimension.Free

open Module Finset

namespace Forecast

noncomputable section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

/-- A state at time t consists of exactly the coordinates of the chosen space. -/
abbrev State (P : Submodule ℂ V) := Fin (finrank ℂ P) → ℂ

def decode (P : Submodule ℂ V) (z : State P) : V :=
  ((finBasis ℂ P).equivFun.symm z : P)

def update (P Q : Submodule ℂ V) (S : V →ₗ[ℂ] V) (b : V) (z : State P) : State Q :=
  (finBasis ℂ Q).equivFun (Q.orthogonalProjectionOnto (S (decode P z) + b))

/-- The only retained input-dependent variable is the previous coordinate vector.
P 0 is the initial space and P (t+1) is the space after input t. -/
def run (P : ℕ → Submodule ℂ V) (S : V →ₗ[ℂ] V) (b : ℕ → V) :
    (t : ℕ) → State (P t)
  | 0 => 0
  | t+1 => update (P t) (P (t+1)) S (b t) (run P S b t)

theorem coordinate_error (P : ℕ → Submodule ℂ V) (S : V →ₗ[ℂ] V)
    (y b : ℕ → V) (cost : V → ℝ) (input : ℕ → ℝ)
    (M N : ℕ) (cutoff τ : ℝ)
    (init : y 0 = 0) (pin : ∀ t, 0 ≤ input t)
    (shift : ∀ v, ‖S v‖^2 + cost v = ‖v‖^2)
    (exactStep : ∀ t, y (t+1) = S (y t) + b t)
    (tailBound : ∀ t, ‖y (t+1) - ((P (t+1)).orthogonalProjectionOnto (y (t+1)) : V)‖^2 ≤
        cutoff^2 * ∑ j ∈ range M, if j ≤ t then input (t-j) else 0)
    (budget : cutoff^2 * M ≤ τ^2) :
    ∑ t ∈ range N, cost (decode (P t) (run P S b t) - y t) ≤
      τ^2 * ∑ t ∈ range N, input t := by
  refine projected_recurrence (fun t => P (t+1)) S
    (fun t => decode (P t) (run P S b t)) y b cost input M N cutoff τ
    ?_ pin shift exactStep ?_ tailBound budget
  · simp [decode, run, init]
  · intro t
    simp only [run, update, decode, LinearEquiv.symm_apply_apply]

#print axioms coordinate_error
end
end Forecast
