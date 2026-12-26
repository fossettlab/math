import CausalWeights
import CausalSupport

open Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Causal
open ContinuousLinearMap Expansion Paths Counts
open scoped ComplexConjugate
local notation "δ₀" => impulse 0

variable {M : ℕ}
def ahead (i : Fin M) : ℤ := i.val
def behind (i : Fin M) : ℤ := - (i.val:ℤ)
lemma ahead_inj : Function.Injective (@ahead M) := by
  intro i j h; simp [ahead,Fin.val_inj] at h; exact h
lemma behind_inj : Function.Injective (@behind M) := by
  intro i j h; simp [behind,Fin.val_inj] at h; exact h

/-- Finite coordinates on any distinct time sites. -/
def put (p : Fin M → ℤ) : Signal M →ₗ[ℂ] Lattice where
  toFun x := ∑ i, x i • impulse (p i)
  map_add' _ _ := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum,mul_smul]

def get (p : Fin M → ℤ) : Lattice →ₗ[ℂ] Signal M where
  toFun y := WithLp.toLp 2 fun i => y (p i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {p : Fin M → ℤ} (x : Signal M) (y : Lattice)

lemma put_def (p : Fin M → ℤ) : put p x = ∑ i, x i • impulse (p i) := rfl

lemma put_at (p : Fin M → ℤ) (n : ℤ) :
    put p x n = ∑ i, if n = p i then x i else 0 := by
  rw [put_def]
  simp only [lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,impulse_at,
    smul_eq_mul,mul_ite,mul_one,mul_zero]

lemma put_site (e : Function.Injective p) (i : Fin M) : put p x (p i) = x i := by
  rw [put_at]
  simp [e.eq_iff]

lemma put_off (n : ℤ) (e : ∀ i, n ≠ p i) : put p x n = 0 := by
  rw [put_at]
  exact Finset.sum_eq_zero fun i _ => if_neg (e i)

lemma get_at (p : Fin M → ℤ) (i : Fin M) : get p y i = y (p i) := rfl

lemma get_put (e : Function.Injective p) : get p (put p x) = x := by
  ext i
  exact put_site _ e _

theorem put_inner (p : Fin M → ℤ) : ⟪put p x,y⟫_ℂ = ⟪x,get p y⟫_ℂ := by
  rw [put_def,sum_inner,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_left,inner_delta,RCLike.inner_apply,get_at,mul_comm]

theorem put_norm (e : Function.Injective p) : ‖put p x‖ = ‖x‖ := by
  have a := put_inner x (put p x) p
  rw [get_put x e] at a
  have b := congrArg (RCLike.re (K := ℂ)) a
  rw [inner_self_eq_norm_sq,inner_self_eq_norm_sq] at b
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp b

lemma put_ahead : From (put ahead x) 0 := by
  intro i e
  exact put_off x _ fun j => by unfold ahead; omega

lemma put_behind : Through (put behind x) 0 := by
  intro i e
  exact put_off x _ fun j => by unfold behind; omega

end Causal
end Chirp
#print axioms Chirp.Causal.get_put
#print axioms Chirp.Causal.put_inner
#print axioms Chirp.Causal.put_norm
#print axioms Chirp.Causal.put_ahead
#print axioms Chirp.Causal.put_behind
