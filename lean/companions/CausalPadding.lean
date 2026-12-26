import CausalPolynomial
import CausalProjection

open Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Causal
open ContinuousLinearMap Expansion Paths Counts
open scoped ComplexConjugate
local notation "δ₀" => impulse 0
variable {M N n H : ℕ} {ρ τ : ℝ} {h : ℕ → ℂ}

/-- Positive lags start at site zero. The direct term is kept separately. -/
def taps (M : ℕ) (h : ℕ → ℂ) : Signal M := WithLp.toLp 2 fun i => h (i.val+1)
def kernel (M : ℕ) (h : ℕ → ℂ) : Op := poly ahead (taps M h)

lemma kernel_laurent (M : ℕ) (h : ℕ → ℂ) : Laurent (kernel M h) := poly_laurent _ _

lemma kernel_support (M : ℕ) (h : ℕ → ℂ) : Through (kernel M h δ₀) (M-1) := by
  rw [kernel,poly_delta]
  intro i e
  exact put_off _ _ fun j => by unfold ahead; omega

lemma kernel_at (pad : ∀ d, M < d → h d = 0) (i : ℕ) :
    kernel M h δ₀ i = h (i+1) := by
  by_cases e : i < M
  · rw [kernel,poly_delta]
    exact put_site _ ahead_inj ⟨i,e⟩
  rw [kernel_support M h _ (by omega),pad _ (by omega)]

theorem past_recover {y : Lattice} (h : Through y 0) (e : From y (1-M)) :
    put behind (get (@behind M) y) = y := by
  apply lp.ext
  funext i
  by_cases a : i ≤ 0 ∧ 1-(M:ℤ) ≤ i
  · let j : Fin M := ⟨(-i).toNat,by omega⟩
    have q : i = behind j := by dsimp [behind,j]; omega
    rw [q,put_site _ behind_inj,get_at]
  rw [put_off _ i (fun j => by unfold behind; omega)]
  rcases lt_or_ge 0 i with t|t
  · exact (h i t).symm
  · exact (e i (by omega)).symm

theorem past_tail (M : ℕ) (x : Lattice) :
    Through (Q x - put behind (get (@behind M) x)) (-(M:ℤ)) := by
  intro i b
  change Q x i - put behind (get (@behind M) x) i = 0
  rw [Q_at]
  split
  · let j : Fin M := ⟨(-i).toNat,by omega⟩
    have q : i = behind j := by dsimp [behind,j]; omega
    rw [q,put_site _ behind_inj,get_at,sub_self]
  · rw [put_behind _ i (by omega),sub_self]

lemma padded_sites (pad : ∀ d, M < d → h d = 0) (x : Signal M) (i : Fin M) :
    kernel M h (put behind x) (ahead i) = hankel M h x i := by
  rw [put_def,map_sum,lp.coeFn_sum,Finset.sum_apply,hankel_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,(kernel_laurent _ _).entry]
  rw [show ahead i - behind j = ((i.val+j.val:ℕ):ℤ) by simp [ahead,behind],kernel_at pad,mul_comm]

/-- Exact factorization of the infinite cut through the ordinary M by M
matrix. The input may have arbitrarily long prehistory. -/
theorem padded (pad : ∀ d, M < d → h d = 0) (x : Lattice) :
    cross (kernel M h) x = put ahead (hankel M h (get behind x)) := by
  have t := (kernel_laurent M h).toPast (kernel_support M h) (past_tail M x)
  rw [show (M:ℤ)-1 + -(M:ℤ) = -1 by ring] at t
  have a := t.annihilated
  rw [map_sub,map_sub,sub_eq_zero] at a
  rw [cross_apply,a]
  generalize get (@behind M) x = w
  have b := (kernel_laurent M h).toPast (kernel_support M h) (put_behind w)
  apply lp.ext
  funext i
  rw [P_at]
  by_cases e : 0 ≤ i ∧ i < M
  · let j : Fin M := ⟨i.toNat,by omega⟩
    rw [if_pos e.1,show i = ahead j by dsimp [ahead,j]; omega,
      put_site _ ahead_inj,padded_sites pad]
  rw [put_off _ i (fun j => by unfold ahead; omega)]
  split
  · exact b i (by omega)
  · rfl

end Causal
end Chirp
#print axioms Chirp.Causal.kernel_at
#print axioms Chirp.Causal.past_recover
#print axioms Chirp.Causal.padded
