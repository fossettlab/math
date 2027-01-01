import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

open Module Submodule
open scoped InnerProductSpace
noncomputable section
namespace Chirp
variable {U V X : Type}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {Y Z : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

/-- K and L can be row edits with outputs on an infinite lattice. For the
cross Gram, discard the joint defects L v and K (G v). -/
theorem cross_gram (A : U →ₗᵢ[ℂ] X) (B : V →ₗᵢ[ℂ] X)
    (G : V →ₗ[ℂ] U) (gram : ∀ u v, ⟪u,G v⟫_ℂ = ⟪A u,B v⟫_ℂ)
    (P Q : X → X) (sep : ∀ u v, ⟪P u,Q v⟫_ℂ = 0) (cp : ∀ u, ‖P u‖ ≤ ‖u‖)
    (K : U →ₗ[ℂ] Y) (L : V →ₗ[ℂ] Z) {e f : ℝ} (he : 0 ≤ e) (hf : 0 ≤ f)
    (left : ∀ u, K u = 0 → ‖A u - P (A u)‖ ≤ e*‖u‖)
    (right : ∀ v, L v = 0 → ‖B v - Q (B v)‖ ≤ f*‖v‖) :
    ∃ R D : V →ₗ[ℂ] U, G = R + D ∧
      finrank ℂ R.range ≤ finrank ℂ K.range + finrank ℂ L.range ∧
      ∀ v, ‖D v‖ ≤ (e+f)*‖v‖ := by
  let S := (K.comp G).ker ⊓ L.ker
  have good (v : V) (hv : v ∈ S) : ‖G v‖ ≤ (e+f)*‖v‖ := by
    have eq : ⟪G v,G v⟫_ℂ =
        ⟪A (G v)-P (A (G v)),B v⟫_ℂ + ⟪P (A (G v)),B v-Q (B v)⟫_ℂ := by
      rw [gram,inner_sub_left,inner_sub_right,sep]; ring
    have h : ‖G v‖^2 ≤ e*‖G v‖*‖v‖ + ‖G v‖*(f*‖v‖) := by
      calc
        _ = ‖⟪G v,G v⟫_ℂ‖ := by
          simp [inner_self_eq_norm_sq_to_K]
        _ ≤ _ := by
          rw [eq]
          apply (norm_add_le _ _).trans
          apply add_le_add
          · exact (norm_inner_le_norm _ _).trans (mul_le_mul (left _ hv.1)
              (B.norm_map v).le (norm_nonneg _) (by positivity))
          · exact (norm_inner_le_norm _ _).trans (mul_le_mul
              ((cp _).trans (A.norm_map _).le) (right v hv.2) (norm_nonneg _) (norm_nonneg _))
    nlinarith [show 0 ≤ (e+f)*‖v‖ by positivity]
  let D := G.comp S.starProjection.toLinearMap
  let R := G-D
  refine ⟨R,D,(sub_add_cancel G D).symm,?_,?_⟩
  · have sub : S ≤ R.ker := by
      intro v hv
      change G v - G (S.starProjection v) = 0
      rw [S.starProjection_eq_self_iff.mpr hv,sub_self]
    have r := finrank_mono sub
    have s := finrank_sup_add_finrank_inf_eq (K.comp G).ker L.ker
    have t := ((K.comp G).ker ⊔ L.ker).finrank_le
    have u := finrank_mono (LinearMap.range_comp_le_range G K)
    have c := (K.comp G).finrank_range_add_finrank_ker
    have d := L.finrank_range_add_finrank_ker
    have z := R.finrank_range_add_finrank_ker
    unfold S at r
    omega
  · intro v
    have mem : S.starProjection v ∈ S := by
      rw [starProjection_apply]; exact (S.orthogonalProjectionOnto v).property
    exact (good _ mem).trans (mul_le_mul_of_nonneg_left
      ((S.starProjection.le_opNorm v).trans
      ((mul_le_mul_of_nonneg_right S.starProjection_norm_le (norm_nonneg _)).trans
      (one_mul _).le)) (add_nonneg he hf))

end Chirp
#print axioms Chirp.cross_gram
