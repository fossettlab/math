import CausalCoordinates

open Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Causal
open ContinuousLinearMap Expansion Paths Counts
open scoped ComplexConjugate
local notation "δ₀" => impulse 0
open Dilation
variable {M N n H : ℕ} {ρ τ : ℝ} {h : ℕ → ℂ}
variable {m : ℕ} {K : Op}

abbrev Update (m : ℕ) := (Line m × ℂ) →ₗ[ℂ] Line m
abbrev Readout (m : ℕ) := (Line m × ℂ) →ₗ[ℂ] ℂ

/-- Output at time t uses the state before update t. -/
def samples (T : Update m) (O : Readout m) (x : Lattice) (t : ℕ) :=
  O (run (fun _ s z => T (s,z)) 0 (fun i => x i) t,x t)

/-- A single pair of constant complex-linear maps, in m scalar
coordinates. Stability is a one-step Euclidean contraction. -/
def Stable (m M : ℕ) (h : ℕ → ℂ) (ρ τ : ℝ) : Prop :=
  0 < ρ ∧ ρ < 1 ∧ ∃ (T : Update m) (O : Readout m),
    (∀ s, len (T (s,0)) ≤ ρ * len s) ∧ O (0,1) = h 0 ∧ Full M h τ (samples T O)

variable [FiniteDimensional ℂ (states K)]

def decode (K : Op) [FiniteDimensional ℂ (states K)] :
    (Line (size K) × ℂ) →ₗ[ℂ] (states K × ℂ) :=
  (coordinates K).symm.toLinearMap.prodMap LinearMap.id

def update (k : Laurent K) (ρ : ℝ) : Update (size K) :=
  (coordinates K).toLinearMap.comp ((step k ρ).comp (decode K))

def readout (K : Op) [FiniteDimensional ℂ (states K)] (d : ℂ) : Readout (size K) :=
  (emit K d).comp (decode K)

lemma update_apply (k : Laurent K) (ρ : ℝ) (s : Line (size K)) (z : ℂ) :
    update k ρ (s,z) = coordinates K (step k ρ ((coordinates K).symm s,z)) := rfl

lemma readout_apply (K : Op) [FiniteDimensional ℂ (states K)] (d : ℂ) (s : Line (size K))
    (z : ℂ) : readout K d (s,z) = emit K d ((coordinates K).symm s,z) := rfl

theorem realize (k : Laurent K) (ρ : ℝ) (d : ℂ) :
    samples (update k ρ) (readout K d) = response K ρ d := by
  funext x t
  have h : run (fun _ s z => update k ρ (s,z)) 0 (fun i => x i) t =
      coordinates K (evolution k ρ x t) := by
    induction t with
    | zero => simp [run,evolution]
    | succ t ih =>
      rw [run,ih,update_apply,LinearEquiv.symm_apply_apply]
      rfl
  rw [samples,readout_apply,h,LinearEquiv.symm_apply_apply,emit_at]

theorem stable_of_response (k : Laurent K) (hp : 0 < ρ) (hu : ρ < 1)
    (g : Full M h τ (response K ρ (h 0))) : Stable (size K) M h ρ τ := by
  refine ⟨hp,hu,update k ρ,readout K (h 0),?_,?_,by rwa [realize]⟩
  · intro s
    rw [update_apply,coordinates_len]
    apply (step_contract k hp.le _).trans
    rw [← coordinates_len ((coordinates K).symm s),LinearEquiv.apply_symm_apply]
  rw [readout_apply,map_zero]
  change (0 : Lattice) 0 + h 0 * 1 = _
  simp

end Causal
end Chirp
#print axioms Chirp.Causal.realize
#print axioms Chirp.Causal.stable_of_response
