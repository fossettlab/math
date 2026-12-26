import CausalMachine
import CausalTail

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
variable {m : ℕ}

def pack (N : ℕ) (x : ℕ → ℂ) := put (@ahead N) (WithLp.toLp 2 fun i => x i.val)

lemma pack_at (N : ℕ) (x : ℕ → ℂ) (i : ℤ) :
    pack N x i = ∑ j ∈ Finset.range N, if i = j then x j else 0 := by
  rw [pack,put_at,← Fin.sum_univ_eq_sum_range]
  rfl

lemma pack_input (N : ℕ) (x : ℕ → ℂ) : (fun i : ℕ => pack N x i) = input N x := by
  funext i
  simp [pack_at,input]

lemma pack_energy (N : ℕ) (x : ℕ → ℂ) : ‖pack N x‖^2 = ∑ j ∈ Finset.range N, ‖x j‖^2 := by
  rw [pack,put_norm _ ahead_inj,PiLp.norm_sq_eq_of_L2,← Fin.sum_univ_eq_sum_range]

theorem pack_fir (N M : ℕ) (h x : ℕ → ℂ) (t : ℕ) :
    fir M h (pack N x) t = Dilation.sample 1 N M h x t := by
  rw [fir_apply,Dilation.sample]
  apply Finset.sum_congr rfl
  intro j _
  rw [pack_at,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_ite,mul_zero,show (t:ℤ)-j = i ↔ t = i+1*j by omega]

lemma prefix_energy (y : Lattice) (M : ℕ) :
    ∑ i ∈ Finset.range M, ‖y i‖^2 ≤ ‖y‖^2 := by
  have a := (energy y).summable.sum_le_tsum
    ((Finset.range M).image (fun i : ℕ => (i:ℤ))) (fun _ _ => sq_nonneg _)
  rw [Finset.sum_image (by intro i _ j _ e; exact Int.ofNat_injective e),
    (energy y).tsum_eq] at a
  exact a

/-- Identify the full-sequence estimate with the finite-input
specification used in the existing definitions of both minima. -/
theorem Full.accurate {T : Update m} {O : Readout m} (s : Full M h τ (samples T O)) :
    Accurate 1 M h τ (fun _ a b => T (a,b)) 0 (fun _ a b => O (a,b)) := by
  intro N R x _ _
  obtain ⟨y,_,f,b⟩ := s (pack N x) (put_ahead _)
  have l := (prefix_energy _ R).trans (pow_le_pow_left₀ (norm_nonneg _) b 2)
  rw [mul_pow,pack_energy] at l
  have u (i : ℕ) : y i = O (run (fun _ a b => T (a,b)) 0 (input N x) i,input N x i) := by
    rw [f,samples,pack_input,show pack N x i = _ from congrFun (pack_input N x) i]
  simpa only [lp.coeFn_sub,Pi.sub_apply,u,pack_fir] using l

theorem Stable.fits (s : Stable m M h ρ τ) : Fits 1 M m h τ := by
  obtain ⟨_,_,T,O,_,_,g⟩ := s
  exact ⟨T,O,g.accurate⟩

theorem Stable.bound (s : Stable m M h ρ τ) :
    general 1 M h τ ≤ stat 1 M h τ ∧ stat 1 M h τ ≤ m :=
  ⟨(Dilation.upper _ _ _ _).1,Nat.find_min' _ s.fits⟩

end Causal
end Chirp
#print axioms Chirp.Causal.pack_fir
#print axioms Chirp.Causal.Full.accurate
#print axioms Chirp.Causal.Stable.fits
#print axioms Chirp.Causal.Stable.bound
