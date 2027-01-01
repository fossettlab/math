import HankelCount
import PathMinMax

open Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Causal
open Expansion Paths Counts
variable {M N n H : ℕ} {ρ τ : ℝ} {h : ℕ → ℂ}

/-- Rank and error of an arbitrary finite matrix approximation. -/
def Cut (M : ℕ) (h : ℕ → ℂ) (r : ℕ) (e : ℝ) : Prop :=
  ∃ F : Signal M →ₗ[ℂ] Signal M, finrank ℂ F.range ≤ r ∧
    ‖(hankel M h-F).toContinuousLinearMap‖ ≤ e

def weight (ρ : ℝ) (h : ℕ → ℂ) (l : ℕ) := (ρ:ℂ)⁻¹ ^ l * h l

def diag (M : ℕ) (ρ : ℝ) (s : ℕ) : Signal M →ₗ[ℂ] Signal M where
  toFun x := WithLp.toLp 2 fun i => (ρ:ℂ)⁻¹^(i.val+s) * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' a x := by ext i; simp; ring

lemma diag_at (M : ℕ) (ρ : ℝ) (s : ℕ) (x : Signal M) (i : Fin M) :
    diag M ρ s x i = (ρ:ℂ)⁻¹^(i.val+s) * x i := rfl

lemma hankel_apply (M : ℕ) (h : ℕ → ℂ) (x : Signal M) (i : Fin M) :
    hankel M h x i = ∑ j : Fin M, h (i.val+j.val+1) * x j := by
  simp only [hankel,Matrix.toEuclideanLin,Matrix.toLpLin_apply,Matrix.mulVec,
    dotProduct,Matrix.of_apply]

theorem weight_hankel (M : ℕ) (h : ℕ → ℂ) (ρ : ℝ) :
    hankel M (weight ρ h) = (diag M ρ 0).comp ((hankel M h).comp (diag M ρ 1)) := by
  ext x i
  simp only [LinearMap.comp_apply,diag_at,hankel_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [weight,pow_add,pow_one,pow_zero]
  ring

theorem diag_bound (hp : 0 < ρ) (hu : ρ ≤ 1) {s : ℕ} (hs : s ≤ 1)
    (x : Signal M) : ‖diag M ρ s x‖ ≤ ρ⁻¹^M * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [diag_at,norm_mul,norm_pow,norm_inv,Complex.norm_of_nonneg hp.le,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_right₀ ((one_le_inv₀ hp).mpr hu) (by omega)) _) (sq_nonneg _)

theorem Cut.nonneg (e : Cut M h n τ) : 0 ≤ τ := by
  obtain ⟨_,_,f⟩ := e
  exact (norm_nonneg _).trans f

theorem Cut.singular (e : Cut M h n τ) : (hankel M h).singularValues n ≤ τ := by
  have p := e.nonneg
  obtain ⟨F,r,f⟩ := e
  refine Paths.upper (Z := ↥F.range) _ F.rangeRestrict r p ?_
  intro x hx
  have z : F x = 0 := congrArg Subtype.val hx
  have t := ((hankel M h-F).toContinuousLinearMap.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right f (norm_nonneg _))
  change ‖hankel M h x - F x‖ ≤ _ at t
  rwa [z,sub_zero] at t

/-- Diagonal row and column weighting preserves the available rank.
The lag at row i and column s is i+s+1. -/
theorem Cut.weighted (e : Cut M h n τ) (hp : 0 < ρ) (hu : ρ ≤ 1) :
    Cut M (weight ρ h) n ((ρ^(2*M))⁻¹ * τ) := by
  have z := e.nonneg
  obtain ⟨F,r,f⟩ := e
  refine ⟨(diag M ρ 0).comp (F.comp (diag M ρ 1)),?_,?_⟩
  · rw [LinearMap.range_comp]
    exact (Submodule.finrank_map_le _ _).trans
      ((Submodule.finrank_mono (LinearMap.range_comp_le_range _ F)).trans r)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let y := diag M ρ 1 x
  rw [weight_hankel]
  change ‖diag M ρ 0 (hankel M h y) - diag M ρ 0 (F y)‖ ≤ _
  rw [← map_sub]
  have t := ((hankel M h-F).toContinuousLinearMap.le_opNorm y).trans
    (mul_le_mul_of_nonneg_right f (norm_nonneg _))
  apply (diag_bound hp hu zero_le_one _).trans
  apply (mul_le_mul_of_nonneg_left (t.trans (mul_le_mul_of_nonneg_left
    (diag_bound hp hu le_rfl x) z)) (by positivity : 0 ≤ ρ⁻¹^M)).trans
  rw [two_mul,pow_add,mul_inv,inv_pow]
  exact le_of_eq (by ring)

end Causal
end Chirp
#print axioms Chirp.Causal.weight_hankel
#print axioms Chirp.Causal.diag_bound
#print axioms Chirp.Causal.Cut.singular
#print axioms Chirp.Causal.Cut.weighted
