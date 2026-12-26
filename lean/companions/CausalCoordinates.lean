import CausalState
import CausalGain

open Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Causal
open ContinuousLinearMap Expansion Paths Counts
open scoped ComplexConjugate
local notation "δ₀" => impulse 0
open Dilation
variable {K : Op} {ρ : ℝ}

def evolution (k : Laurent K) (ρ : ℝ) (x : Lattice) :=
  run (fun _ s z => step k ρ (s,z)) 0 (fun t => x t)

/-- Time t is the state immediately before input t. -/
theorem evolution_at (k : Laurent K) (ρ : ℝ) (x : Lattice) (t i : ℕ) :
    (evolution k ρ x t).val i =
      ∑ l ∈ Finset.range t, (ρ:ℂ)^(l+1) * K δ₀ (i+(l:ℤ)) * x ((t:ℤ)-(l+1)) := by
  induction t generalizing i with
  | zero => simp [evolution,run]
  | succ t ih =>
    change (step k ρ (evolution k ρ x t,x t)).val i = _
    rw [step_at,Finset.sum_range_succ',Nat.cast_succ,← Nat.cast_succ i,
      ih (i+1),mul_add,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro l _
      rw [Nat.cast_succ,Nat.cast_succ,show (i:ℤ)+1+l = i+(l+1) by ring,
        show (t:ℤ)+1-(l+1+1) = t-(l+1) by ring,pow_succ _ (l+1)]
      ring
    · simp
      ring

theorem emit_at (k : Laurent K) (ρ : ℝ) (d : ℂ) (x : Lattice) (t : ℕ) :
    emit K d (evolution k ρ x t,x t) = response K ρ d x t := by
  change (evolution k ρ x t).val (↑(0:ℕ)) + d*x t = _
  rw [evolution_at,response]
  simp only [series,dampedColumn,Nat.cast_zero,zero_add]

abbrev size (K : Op) := finrank ℂ (states K)

def coordinates (K : Op) [FiniteDimensional ℂ (states K)] :
    states K ≃ₗ[ℂ] Line (size K) :=
  (stdOrthonormalBasis ℂ (states K)).repr.toLinearEquiv.trans
    (WithLp.linearEquiv 2 ℂ _)

def len {m : ℕ} (z : Line m) : ℝ := ‖(WithLp.toLp 2 z : Signal m)‖

theorem coordinates_len [FiniteDimensional ℂ (states K)] (s : states K) :
    len (coordinates K s) = ‖s‖ :=
  (stdOrthonormalBasis ℂ (states K)).repr.norm_map s

end Causal
end Chirp
#print axioms Chirp.Causal.evolution_at
#print axioms Chirp.Causal.emit_at
#print axioms Chirp.Causal.coordinates_len
