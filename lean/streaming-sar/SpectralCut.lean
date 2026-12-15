import Coordinates
import Mathlib.Analysis.InnerProductSpace.Positive

namespace Forecast
open Module Finset Submodule
open scoped InnerProductSpace
noncomputable section
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [FiniteDimensional ℂ X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  [FiniteDimensional ℂ Y] (J : X →ₗ[ℂ] Y)

abbrev Index (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] :=
  Fin (finrank ℂ X)

/-- The finite singular spectrum, with multiplicities and zero padding to the
dimension of the input. The same definition works in both supported toolchains. -/
def sigma (i : Index X) : ℝ :=
  Real.sqrt (J.isPositive_adjoint_comp_self.isSymmetric.eigenvalues rfl i)

theorem sigma_sq (i : Index X) :
    sigma J i ^ 2 = J.isPositive_adjoint_comp_self.isSymmetric.eigenvalues rfl i :=
  Real.sq_sqrt (J.isPositive_adjoint_comp_self.nonneg_eigenvalues rfl i)

def basisR := J.isPositive_adjoint_comp_self.isSymmetric.eigenvectorBasis rfl

def active (τ : ℝ) := {i : Index X // τ < sigma J i}

instance (τ : ℝ) : Fintype (active J τ) := by unfold active; infer_instance

def strong (τ : ℝ) : Submodule ℂ X :=
  span ℂ (Set.range (fun i : active J τ => basisR J i.val))

theorem count_strong (τ : ℝ) : finrank ℂ (strong J τ) = Fintype.card (active J τ) := by
  exact finrank_span_eq_card ((basisR J).orthonormal.linearIndependent.comp
    (fun i : active J τ => i.val) Subtype.val_injective)

theorem cut_energy (x : X) :
    ‖J x‖^2 = ∑ i : Index X, sigma J i ^ 2 * ‖⟪basisR J i, x⟫_ℂ‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← LinearMap.adjoint_inner_right,
    ← (basisR J).sum_inner_mul_inner, map_sum]
  refine sum_congr rfl fun i _ => ?_
  have h := J.isPositive_adjoint_comp_self.isSymmetric.eigenvectorBasis_apply_self_apply rfl x i
  rw [← sigma_sq J i] at h
  simp only [OrthonormalBasis.repr_apply_apply, LinearMap.comp_apply] at h
  unfold basisR
  rw [h, mul_left_comm, RCLike.re_ofReal_mul, inner_mul_symm_re_eq_norm, norm_mul,
    norm_inner_symm (𝕜 := ℂ) x, pow_two (‖_‖ : ℝ)]

theorem strong_mem (τ : ℝ) (i : Index X) (hi : τ < sigma J i) :
    basisR J i ∈ strong J τ :=
  subset_span ⟨⟨i, hi⟩, rfl⟩

theorem weak_gain (τ : ℝ) (x : X) (hx : x ∈ (strong J τ)ᗮ) :
    ‖J x‖^2 ≤ τ^2 * ‖x‖^2 := by
  rw [cut_energy, ← (basisR J).sum_sq_norm_inner_right x, mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : τ < sigma J i
  · simp [hx _ (strong_mem J τ i hi)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_not_gt hi) 2) (sq_nonneg _)

#print axioms count_strong
#print axioms cut_energy
#print axioms weak_gain
end
end Forecast
