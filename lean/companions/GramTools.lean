import PhysicalWindow

open MeasureTheory Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
open Expansion

variable {U V X Y : Type}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
  {C B α w : ℝ} {H p : ℕ}

lemma adjoint_contraction (A : X →ₗ[ℂ] V) (a : ∀ x, ‖A x‖ ≤ ‖x‖) (v : V) :
    ‖ContinuousLinearMap.adjoint A.toContinuousLinearMap v‖ ≤ ‖v‖ := by
  let y := ContinuousLinearMap.adjoint A.toContinuousLinearMap v
  have h := norm_inner_le_norm (𝕜 := ℂ) (A.toContinuousLinearMap y) v
  rw [← ContinuousLinearMap.adjoint_inner_right] at h
  change ‖inner ℂ y y‖ ≤ ‖A y‖ * ‖v‖ at h
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at h
  change ‖y‖ ≤ _
  nlinarith [mul_le_mul_of_nonneg_right (a y) (norm_nonneg v),norm_nonneg y,norm_nonneg v]

/-- Pull a small error between different spaces back along contractions.
In particular the middle operator may have lattice-valued output. -/
theorem Edit.pair {T : U →ₗ[ℂ] V} (h : Edit H p C T)
    (A : X →ₗ[ℂ] V) (D : Y →ₗ[ℂ] U)
    (a : ∀ x, ‖A x‖ ≤ ‖x‖) (d : ∀ y, ‖D y‖ ≤ ‖y‖)
    {G : Y →ₗ[ℂ] X} (e : ∀ x y, ⟪x,G y⟫_ℂ = ⟪A x,T (D y)⟫_ℂ) :
    Edit H p C G := by
  let L := ContinuousLinearMap.adjoint A.toContinuousLinearMap
  have eq : G = L.toLinearMap.comp (T.comp D) := by
    apply LinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [e]
    exact (ContinuousLinearMap.adjoint_inner_right A.toContinuousLinearMap x (T (D y))).symm
  rw [eq]
  exact (h.restrict D d).post _ (adjoint_contraction A a)

/-- The defect of the finite synthesis is the double sum of the
pairwise defects. No factor counting frequency nodes occurs here. -/
theorem gram_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ι → X →ₗ[ℂ] Y) (Q : ι → X →ₗ[ℂ] X)
    (complete : ∀ x y, (∑ i, ⟪x,Q i y⟫_ℂ) = ⟪x,y⟫_ℂ) :
    (LinearMap.adjoint (∑ i, A i)).comp (∑ i, A i) - LinearMap.id =
      ∑ i, ∑ j, ((LinearMap.adjoint (A i)).comp (A j) - if i = j then Q i else 0) := by
  apply LinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp only [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.sum_apply,LinearMap.id_apply,
    inner_sub_right,LinearMap.adjoint_inner_right,sum_inner,inner_sum,complete]
  rw [Finset.sum_comm]


end Rect
end Chirp
#print axioms Chirp.Rect.Edit.pair
#print axioms Chirp.Rect.gram_sum
