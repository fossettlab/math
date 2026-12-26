import CausalMachine

open Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Causal
open ContinuousLinearMap Expansion Paths Counts
open scoped ComplexConjugate
local notation "δ₀" => impulse 0
open Dilation
open Correction
variable {M N n H : ℕ} {ρ τ : ℝ} {h : ℕ → ℂ}

/-- Section 4 conversion lemma. The starting approximation is an
arbitrary complex-linear map, with no Hankel or stability constraint.
The direct tap is restored exactly. -/
theorem conversion (pad : ∀ j, M < j → h j = 0) (c : Cut M h n τ)
    (hp : 0 < ρ) (hu : ρ < 1) :
    ∃ m ≤ n, Stable m M h ρ ((ρ^(2*M))⁻¹ * Real.artanh ρ * τ) := by
  obtain ⟨E,e,b,r⟩ := c.damped pad hp hu
  let K := kernel M (weight ρ h)-E
  have k : Laurent K := (kernel_laurent _ _).sub e
  letI : FiniteDimensional ℂ (states K) := r.1
  refine ⟨size K,r.2,stable_of_response k hp hu ?_⟩
  rw [mul_right_comm]
  exact full_gain pad e (mul_nonneg (by positivity) c.nonneg) b hp hu

theorem Stable.relax {a b : ℝ} {w : ℕ → ℂ}
    (s : Stable n M h ρ a) (direct : h 0 = w 0)
    (cost : ∀ x, ‖fir M h x - fir H w x‖ ≤ b*‖x‖) (room : b+a ≤ τ) :
    Stable n H w ρ τ := by
  obtain ⟨p,u,T,O,c,d,g⟩ := s
  exact ⟨p,u,T,O,c,d.trans direct,g.relax cost room⟩

end Causal
end Chirp
#print axioms Chirp.Causal.conversion
#print axioms Chirp.Causal.Stable.relax
