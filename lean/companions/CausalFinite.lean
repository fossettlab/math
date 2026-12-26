import CausalLower
import CausalConversion
import SphereAntipodes

open Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Causal
open ContinuousLinearMap Expansion Paths Counts
open scoped ComplexConjugate
local notation "δ₀" => impulse 0
open Dilation
open Correction Forecast
variable {M N n H : ℕ} {ρ τ : ℝ} {h : ℕ → ℂ}

abbrev cutCount (M : ℕ) (h : ℕ → ℂ) (τ : ℝ) :=
  Fintype.card (active (hankel M h) τ)

/-- The finite estimate in Section 1, valid for every scalar FIR.
The strict count is taken on the original square, at both thresholds. -/
theorem finite_memory (hm : 0 < M) (pad : ∀ i, M < i → h i = 0) (ht : 0 ≤ τ) :
    let Λ := Real.exp 2 * Real.artanh (Real.exp (-(1/(M:ℝ))))
    cutCount M h τ ≤ general 1 M h τ ∧ general 1 M h τ ≤ stat 1 M h τ ∧
      stat 1 M h τ ≤ cutCount M h (τ/Λ) := by
  have r := damping_range hm
  let Λ := Real.exp 2 * Real.artanh (damping M)
  have p : 0 < Λ := mul_pos (Real.exp_pos _) (Real.artanh_pos r)
  let n := cutCount M h (τ/Λ)
  have e : (hankel M h).singularValues n ≤ τ/Λ := by
    by_contra! a
    exact (lt_irrefl n) ((Paths.gt_iff _ (div_nonneg ht p.le)).mp a)
  have c : Cut M h n (τ/Λ) := Paths.approximation _ e
  obtain ⟨m,b,g⟩ := conversion pad c r.1 r.2
  rw [amplification hm,show Real.exp 2 * Real.artanh (damping M) * (τ/Λ) = τ from
    mul_div_cancel₀ _ p.ne'] at g
  exact ⟨nonlinear_lower Sphere.real_antipodes pad ht,g.bound.1,g.bound.2.trans b⟩

end Causal
end Chirp
#print axioms Chirp.Causal.finite_memory
