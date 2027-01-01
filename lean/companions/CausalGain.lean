import CausalPrefix
import CausalAAK

open Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Causal
open ContinuousLinearMap Expansion Paths Counts
open scoped ComplexConjugate
local notation "δ₀" => impulse 0
open Correction
variable {M N n H : ℕ} {ρ τ : ℝ} {h : ℕ → ℂ}
variable {E K : Op}

/-- The calculated samples agree with an entire square-summable output,
including every sample after the last nonzero input. -/
def Full (M : ℕ) (h : ℕ → ℂ) (τ : ℝ) (Y : Lattice → ℕ → ℂ) : Prop :=
  ∀ x : Lattice, From x 0 → ∃ y : Lattice,
    From y 0 ∧ (∀ t : ℕ, y t = Y x t) ∧ ‖fir M h x - y‖ ≤ τ * ‖x‖

def response (K : Op) (ρ : ℝ) (d : ℂ) (x : Lattice) (t : ℕ) :=
  series (dampedColumn K ρ) x t + d*x t

theorem error_sequence (e : Laurent E) (ht : 0 ≤ τ) (g : ∀ x, ‖E x‖ ≤ τ*‖x‖)
    (hp : 0 ≤ ρ) (hu : ρ < 1) {x : Lattice} (hx : From x 0) :
    ∃ y : Lattice, From y 0 ∧ (∀ t : ℕ, y t = series (dampedColumn E ρ) x t) ∧
      ‖y‖ ≤ τ * Real.artanh ρ * ‖x‖ := by
  apply full_tail (mul_nonneg (mul_nonneg ht (Real.artanh_nonneg hp)) (norm_nonneg _))
  intro N
  exact ⟨_,radial_fir_gain e ht g hp hu N x,fun _ ht => radial_sample _ _ hx ht⟩

lemma restore (E : Op) (hp : 0 < ρ) (pad : ∀ j, M < j → h j = 0) (l : ℕ) :
    dampedColumn (kernel M (weight ρ h)-E) ρ l = h (l+1)-dampedColumn E ρ l := by
  have p : ∀ j, M < j → weight ρ h j = 0 := fun j hj => by rw [weight,pad _ hj,mul_zero]
  rw [dampedColumn,dampedColumn,sub_apply,lp.coeFn_sub,Pi.sub_apply,kernel_at p,weight,
    mul_sub,inv_pow,mul_inv_cancel_left₀ (by exact pow_ne_zero _ (by exact_mod_cast hp.ne'))]

theorem full_gain (pad : ∀ j, M < j → h j = 0) (e : Laurent E)
    (ht : 0 ≤ τ) (g : ∀ x, ‖E x‖ ≤ τ*‖x‖) (hp : 0 < ρ) (hu : ρ < 1) :
    Full M h (τ * Real.artanh ρ) (response (kernel M (weight ρ h)-E) ρ (h 0)) := by
  intro x hx
  obtain ⟨z,hz,u,b⟩ := error_sequence e ht g hp.le hu hx
  refine ⟨fir M h x-z,?_,?_,by rw [sub_sub_cancel]; exact b⟩
  · intro i a
    rw [lp.coeFn_sub,Pi.sub_apply,fir_past M h hx i a,hz i a,sub_self]
  intro t
  rw [lp.coeFn_sub,Pi.sub_apply,u,fir_series hx t (fun i a _ => pad i a),response]
  simp only [series,restore E hp pad,sub_mul,Finset.sum_sub_distrib]
  ring

theorem Full.relax {a b : ℝ} {Y : Lattice → ℕ → ℂ} {w : ℕ → ℂ}
    (g : Full M h a Y) (cost : ∀ x, ‖fir M h x - fir H w x‖ ≤ b*‖x‖)
    (room : b+a ≤ τ) : Full H w τ Y := by
  intro x hx
  obtain ⟨y,s,e,d⟩ := g x hx
  refine ⟨y,s,e,?_⟩
  have r := norm_sub_le_norm_sub_add_norm_sub (fir H w x) (fir M h x) y
  rw [norm_sub_rev (fir H w x) (fir M h x)] at r
  have t := r.trans (add_le_add (cost x) d)
  rw [← add_mul] at t
  exact t.trans (mul_le_mul_of_nonneg_right room (norm_nonneg _))

end Causal
end Chirp
#print axioms Chirp.Causal.error_sequence
#print axioms Chirp.Causal.restore
#print axioms Chirp.Causal.full_gain
#print axioms Chirp.Causal.Full.relax
