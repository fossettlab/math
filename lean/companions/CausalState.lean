import CausalAAK
import Minima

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

lemma delta_past : Through δ₀ 0 := by
  intro i e
  rw [impulse_at,if_neg (by omega)]

lemma first_mem (K : Op) : P (K δ₀) ∈ states K :=
  ⟨δ₀,by change cross K δ₀ = _; rw [cross_apply,delta_past.fixed]⟩

lemma discard (y : Lattice) : P (S (-1) (P y)) = P (S (-1) y) := by
  have e := (((P_tail y).shift (-1)).tighter (by norm_num : (-1:ℤ)+ -1 ≤ -1)).annihilated
  rw [map_sub,map_sub,sub_eq_zero] at e
  exact e.symm

/-- The backward shift preserves the actual Hankel range. -/
theorem backward_mem (k : Laurent K) (y : states K) : P (S (-1) y.val) ∈ states K := by
  obtain ⟨x,hx⟩ := y.property
  have b := ((Q_past x).shift (-1)).tighter (by norm_num : (0:ℤ)+ -1 ≤ 0)
  refine ⟨S (-1) (Q x),?_⟩
  rw [← hx]
  change cross K (S (-1) (Q x)) = P (S (-1) (cross K x))
  rw [cross_apply,b.fixed,k,cross_apply,discard]

def step (k : Laurent K) (ρ : ℝ) : (states K × ℂ) →ₗ[ℂ] states K where
  toFun z := ⟨(ρ:ℂ) • (P (S (-1) z.1.val) + z.2 • P (K δ₀)),
    Submodule.smul_mem _ _ (Submodule.add_mem _ (backward_mem k z.1)
      (Submodule.smul_mem _ _ (first_mem K)))⟩
  map_add' a b := by
    apply Subtype.ext
    simp [add_smul,smul_add,add_add_add_comm]
  map_smul' c z := by
    apply Subtype.ext
    simp [smul_add,smul_smul,mul_left_comm,mul_comm]
    rw [mul_smul]
    rfl

def emit (K : Op) (d : ℂ) : (states K × ℂ) →ₗ[ℂ] ℂ where
  toFun z := z.1.val 0 + d*z.2
  map_add' _ _ := by simp [mul_add,add_add_add_comm]
  map_smul' _ _ := by simp [mul_add,mul_left_comm]

theorem step_contract (k : Laurent K) (hp : 0 ≤ ρ) (y : states K) :
    ‖step k ρ (y,0)‖ ≤ ρ * ‖y‖ := by
  change ‖(ρ:ℂ) • (P (S (-1) y.val) + (0:ℂ) • P (K δ₀))‖ ≤ _
  rw [zero_smul,add_zero,norm_smul,Complex.norm_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left ((P_norm _).trans (shift_norm _ y.val).le) hp

lemma step_at (k : Laurent K) (ρ : ℝ) (y : states K) (x : ℂ) (i : ℕ) :
    (step k ρ (y,x)).val i = (ρ:ℂ) * (y.val (i+1) + x * K δ₀ i) := by
  change (ρ:ℂ) * (P (S (-1) y.val) i + x * P (K δ₀) i) = _
  rw [P_at,P_at,if_pos (by omega),if_pos (by omega),shift_at,sub_neg_eq_add]

end Causal
end Chirp
#print axioms Chirp.Causal.backward_mem
#print axioms Chirp.Causal.step_contract
#print axioms Chirp.Causal.step_at
