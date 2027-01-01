import Interlace

open Forecast Module Submodule
noncomputable section
namespace Chirp
variable {U X : Type}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]

open scoped InnerProductSpace

lemma embed_dim (hd : finrank ℂ U ≤ finrank ℂ X) : Nonempty (U →ₗᵢ[ℂ] X) := by
  let f := (stdOrthonormalBasis ℂ X) ∘ Fin.castLE hd
  let S := span ℂ (Set.range f)
  have hS : finrank ℂ S = finrank ℂ U := by
    rw [show finrank ℂ S = Fintype.card (Fin (finrank ℂ U)) from
      finrank_span_eq_card ((stdOrthonormalBasis ℂ X).orthonormal.linearIndependent.comp
        _ (Fin.castLE_injective hd)), Fintype.card_fin]
  let e := (stdOrthonormalBasis ℂ U).repr.trans
    ((stdOrthonormalBasis ℂ S).reindex (finCongr hS)).repr.symm
  exact ⟨S.subtypeₗᵢ.comp e.toLinearIsometry⟩

lemma match_norm (A B : U →ₗ[ℂ] X) (h : ∀ x, ‖A x‖ = ‖B x‖) :
    ∃ W : X →ₗᵢ[ℂ] X, ∀ x, W (A x) = B x := by
  obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective A.rangeRestrict
    A.range_rangeRestrict
  have section_eq (y : A.range) : A (g y) = y.val :=
    congrArg Subtype.val (DFunLike.congr_fun hg y)
  let Q : A.range →ₗᵢ[ℂ] X := {
    toLinearMap := B.comp g
    norm_map' := fun y => by
      change ‖B (g y)‖ = ‖y.val‖
      rw [← h, section_eq] }
  refine ⟨Q.extend,fun x => ?_⟩
  rw [show A x = (A.rangeRestrict x).val from rfl, Q.extend_apply]
  change B (g (A.rangeRestrict x)) = B x
  rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, ← h, map_sub, section_eq]
  simp

def rootGram (Z : U →ₗ[ℂ] X) : U →ₗ[ℂ] U where
  toFun x := (basisR Z).repr.symm (WithLp.toLp 2 fun i =>
    (sigma Z i : ℂ) * (basisR Z).repr x i)
  map_add' x y := by
    apply (basisR Z).repr.injective
    ext i; simp [mul_add]
  map_smul' c x := by
    apply (basisR Z).repr.injective
    ext i; simp [mul_left_comm]

lemma root_coord (Z : U →ₗ[ℂ] X) (x : U) (i : Index U) :
    ⟪basisR Z i, rootGram Z x⟫_ℂ = (sigma Z i : ℂ) * ⟪basisR Z i,x⟫_ℂ := by
  rw [← OrthonormalBasis.repr_apply_apply, ← OrthonormalBasis.repr_apply_apply]
  simp [rootGram]

lemma root_norm (Z : U →ₗ[ℂ] X) (x : U) : ‖rootGram Z x‖ = ‖Z x‖ := by
  suffices h : ‖rootGram Z x‖ ^ 2 = ‖Z x‖ ^ 2 by
    nlinarith [norm_nonneg (rootGram Z x), norm_nonneg (Z x)]
  rw [← (basisR Z).sum_sq_norm_inner_right, cut_energy Z]
  apply Finset.sum_congr rfl
  intro i _
  rw [root_coord, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ sigma Z i from Real.sqrt_nonneg _), mul_pow]

lemma root_dist (Z : U →ₗ[ℂ] X) (x : U) :
    ‖rootGram Z x - x‖ ≤ ‖LinearMap.adjoint Z (Z x) - x‖ := by
  suffices h : ‖rootGram Z x - x‖ ^ 2 ≤ ‖LinearMap.adjoint Z (Z x) - x‖ ^ 2 by
    nlinarith [norm_nonneg (LinearMap.adjoint Z (Z x) - x)]
  rw [← (basisR Z).sum_sq_norm_inner_right, ← (basisR Z).sum_sq_norm_inner_right
    (LinearMap.adjoint Z (Z x) - x)]
  apply Finset.sum_le_sum
  intro i _
  have h := Z.isPositive_adjoint_comp_self.isSymmetric.eigenvectorBasis_apply_self_apply rfl x i
  rw [← sigma_sq Z i] at h
  simp only [OrthonormalBasis.repr_apply_apply, LinearMap.comp_apply] at h
  have he : ⟪basisR Z i, LinearMap.adjoint Z (Z x)⟫_ℂ =
      ((sigma Z i ^ 2 : ℝ) : ℂ) * ⟪basisR Z i,x⟫_ℂ := h
  rw [inner_sub_right,inner_sub_right,root_coord,he,← sub_one_mul,← sub_one_mul,
    norm_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real]
  apply pow_le_pow_left₀ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show sigma Z i ^ 2 - 1 =
    (sigma Z i - 1) * (sigma Z i + 1) by ring, abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) (le_trans
    (le_add_of_nonneg_left (show 0 ≤ sigma Z i from Real.sqrt_nonneg _)) (le_abs_self _))

/-- Appendix A.4. A rectangular synthesis operator can be replaced at exactly
the same rank and norm budgets. No lower bound on singular values is needed. -/
theorem replace_isometry (Z : U →ₗ[ℂ] X) (dim : finrank ℂ U ≤ finrank ℂ X)
    (K : U →ₗ[ℂ] U) {e : ℝ} (he : 0 ≤ e)
    (defect : ∀ x, K x = 0 → ‖LinearMap.adjoint Z (Z x) - x‖ ≤ e * ‖x‖) :
    ∃ (W : U →ₗᵢ[ℂ] X) (R D : U →ₗ[ℂ] X),
      Z - W.toLinearMap = R + D ∧ finrank ℂ R.range ≤ finrank ℂ K.range ∧
      ∀ x, ‖D x‖ ≤ e * ‖x‖ := by
  obtain ⟨J⟩ := embed_dim dim
  obtain ⟨T,hT⟩ := match_norm (J.toLinearMap.comp (rootGram Z)) Z
    (fun x => (J.norm_map _).trans (root_norm Z x))
  let W := T.comp J
  have pol (x : U) : W (rootGram Z x) = Z x := hT x
  let B := Z - W.toLinearMap
  have good (x : U) (hx : K x = 0) : ‖B x‖ ≤ e * ‖x‖ := by
    change ‖Z x - W x‖ ≤ _
    rw [← pol, ← map_sub, W.norm_map]
    exact (root_dist Z x).trans (defect x hx)
  let D := B.comp K.ker.starProjection.toLinearMap
  let R := B - D
  refine ⟨W,R,D,(sub_add_cancel B D).symm,?_,?_⟩
  · have sub : K.ker ≤ R.ker := by
      intro x hx
      change B x - B (K.ker.starProjection x) = 0
      rw [K.ker.starProjection_eq_self_iff.mpr hx, sub_self]
    have le := finrank_mono sub
    have a := R.finrank_range_add_finrank_ker
    have b := K.finrank_range_add_finrank_ker
    omega
  · intro x
    have le := K.ker.starProjection.le_opNorm x
    have sm : ‖K.ker.starProjection x‖ ≤ ‖x‖ := le.trans
      ((mul_le_mul_of_nonneg_right K.ker.starProjection_norm_le (norm_nonneg _)).trans
        (one_mul _).le)
    exact (good (K.ker.starProjection x) (by rw [starProjection_apply]; exact (K.ker.orthogonalProjectionOnto x).property)).trans
        (mul_le_mul_of_nonneg_left sm he)

end Chirp
#print axioms Chirp.replace_isometry
