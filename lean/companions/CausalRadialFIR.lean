import CausalRadial

open Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Causal
open ContinuousLinearMap Expansion Paths Counts
open scoped ComplexConjugate
local notation "δ₀" => impulse 0
open Correction AddCircle
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩
variable {E : Op} {τ ρ r : ℝ} {z w : ℂ} {N : ℕ}

/-- The square truncation gives exactly d copies on anti-diagonal d
through lag N. Later coefficients need no exact evaluation. -/
def radialTap (E : Op) (N : ℕ) (ρ : ℝ) (d : ℕ) :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
    if i+j+1 = d then part E (i+j) ρ else 0

lemma radial_zero (E : Op) (N : ℕ) (ρ : ℝ) : radialTap E N ρ 0 = 0 := by
  simp [radialTap]

theorem radial_prefix (E : Op) (ρ : ℝ) {l : ℕ} (h : l < N) :
    radialTap E N ρ (l+1) = (ρ:ℂ)^(l+1) * E δ₀ l := by
  trans ∑ i ∈ Finset.range N, if i < l+1 then part E l ρ else 0
  · apply Finset.sum_congr rfl
    intro i _
    split
    · rw [Finset.sum_eq_single (l-i)]
      · rw [show i+(l-i) = l by omega,if_pos rfl]
      · intro j _ hj
        exact if_neg (by omega)
      · intro e
        rw [Finset.mem_range] at e
        omega
    · exact Finset.sum_eq_zero fun j _ => if_neg (by omega)
  rw [← Finset.sum_filter,show (Finset.range N).filter (fun i => i < l+1) = Finset.range (l+1)
    by ext i; simp only [Finset.mem_filter,Finset.mem_range]; omega]
  have z : (l:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,part,Nat.cast_add,Nat.cast_one]
  field_simp

lemma fourier_nat (m : ℕ) (z : UnitCircle) : fourier (m:ℤ) z = fourier 1 z ^ m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,fourier_add,ih,pow_succ]

theorem radial_transfer (E : Op) (N : ℕ) (ρ : ℝ) (z : UnitCircle) :
    transfer (2*N) (radialTap E N ρ) z = radial E N (fourier 1 z) ρ := by
  rw [transfer_apply]
  simp only [radialTap,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_eq_single (i+j+1)]
  · rw [if_pos rfl,fourier_nat]
  · intro d _ hd
    exact if_neg (Ne.symm hd)
  · rw [Finset.mem_range] at hi hj ⊢
    omega

theorem radial_fir_gain (e : Laurent E) (ht : 0 ≤ τ) (g : ∀ x, ‖E x‖ ≤ τ*‖x‖)
    (hp : 0 ≤ ρ) (hu : ρ < 1) (N : ℕ) (x : Lattice) :
    ‖fir (2*N) (radialTap E N ρ) x‖ ≤ τ * Real.artanh ρ * ‖x‖ := by
  apply fir_gain
  intro z
  rw [radial_transfer]
  exact radial_gain e ht g hp hu N (unit_fourier 1 z)

end Causal
end Chirp
#print axioms Chirp.Causal.radial_prefix
#print axioms Chirp.Causal.radial_transfer
#print axioms Chirp.Causal.radial_fir_gain
