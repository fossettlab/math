import CausalRadialFIR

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

/-- Positive-lag convolution, with coefficient a l acting at lag l+1. -/
def series (a : ℕ → ℂ) (x : Lattice) (t : ℕ) :=
  ∑ l ∈ Finset.range t, a l * x ((t:ℤ) - ((l:ℤ)+1))

lemma fir_past (M : ℕ) (h : ℕ → ℂ) {x : Lattice} (hx : From x 0) :
    From (fir M h x) 0 := by
  intro i a
  rw [fir_apply]
  exact Finset.sum_eq_zero fun d _ => by rw [hx (i-d) (by omega),mul_zero]

theorem fir_series {x : Lattice} (hx : From x 0) (t : ℕ)
    (pad : ∀ d, M < d → d ≤ t → h d = 0) :
    fir M h x t = h 0 * x t + series (fun l => h (l+1)) x t := by
  rw [fir_apply,Finset.sum_range_succ']
  simp only [Nat.cast_zero,sub_zero,Nat.cast_add,Nat.cast_one]
  rw [add_comm]
  congr 1
  unfold series
  rcases le_total M t with e|e
  · apply Finset.sum_subset (Finset.range_mono e)
    intro i hi a
    rw [Finset.mem_range] at hi a
    rw [pad _ (by omega) (by omega),zero_mul]
  symm
  apply Finset.sum_subset (Finset.range_mono e)
  intro i _ a
  rw [Finset.mem_range] at a
  rw [hx _ (by omega),mul_zero]

def dampedColumn (T : Op) (ρ : ℝ) (l : ℕ) := (ρ:ℂ)^(l+1) * T δ₀ l

theorem radial_sample (E : Op) (ρ : ℝ) {x : Lattice} (hx : From x 0) {t : ℕ} (ht : t ≤ N) :
    fir (2*N) (radialTap E N ρ) x t = series (dampedColumn E ρ) x t := by
  rw [fir_series hx t (fun i a b => by omega),radial_zero,zero_mul,zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  exact congrArg (fun a : ℂ => a * x ((t:ℤ)-(i+1))) (radial_prefix E ρ (hi.trans_le ht))

/-- Prefix estimates with a common bound include the entire output
tail. The witness is an element of the actual square-summable space. -/
theorem full_tail {a : ℕ → ℂ} {B : ℝ} (hb : 0 ≤ B)
    (p : ∀ N : ℕ, ∃ y : Lattice, ‖y‖ ≤ B ∧ ∀ i : ℕ, i ≤ N → y i = a i) :
    ∃ y : Lattice, From y 0 ∧ (∀ i : ℕ, y i = a i) ∧ ‖y‖ ≤ B := by
  let f := fun i : ℤ => if 0 ≤ i then a i.toNat else 0
  have e (s : Finset ℤ) : ∑ i ∈ s, ‖f i‖^2 ≤ B^2 := by
    obtain ⟨y,b,c⟩ := p (s.sup Int.toNat)
    apply le_trans _ (pow_le_pow_left₀ (norm_nonneg _) b 2)
    rw [← (energy y).tsum_eq]
    apply le_trans _ ((energy y).summable.sum_le_tsum s (fun _ _ => sq_nonneg _))
    apply Finset.sum_le_sum
    intro i hi
    unfold f
    split
    · next l =>
        rw [← c i.toNat (Finset.le_sup (f := Int.toNat) hi),Int.toNat_of_nonneg l]
    · simp
  let y : Lattice := ⟨f,memℓp_gen' (C := B^2) (by simpa using e)⟩
  refine ⟨y,fun i a => if_neg (not_le.mpr a),fun i => ?_,?_⟩
  · change f i = _
    simp [f]
  apply lp.norm_le_of_forall_sum_le (by norm_num) hb
  intro s
  simpa using e s

end Causal
end Chirp
#print axioms Chirp.Causal.fir_series
#print axioms Chirp.Causal.radial_sample
#print axioms Chirp.Causal.full_tail
