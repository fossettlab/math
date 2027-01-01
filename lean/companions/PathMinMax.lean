import Agreement
import Interlace

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast

variable {X Y Z : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [FiniteDimensional ℂ Z]
variable {n : ℕ} {t : ℝ}

/-- Index zero is the largest singular value. Counts always use a strict test. -/
theorem gt_iff (A : X →ₗ[ℂ] Y) (ht : 0 ≤ t) :
    t < A.singularValues n ↔ n < Fintype.card (active A t) := by
  constructor
  · intro h
    have hn : n < finrank ℂ X := by
      by_contra! e
      rw [A.singularValues_of_finrank_le e] at h
      exact ht.not_gt h
    let f : Fin (n+1) → active A t := fun i => ⟨⟨i.val,by omega⟩,by
      rw [sigma_eq_mathlib]
      exact h.trans_le (A.singularValues_antitone (show i.val ≤ n by omega))⟩
    have inj : Function.Injective f :=
      fun _ _ e => Fin.ext (congrArg (fun j : active A t => j.val.val) e)
    simpa only [Fintype.card_fin,Nat.succ_le_iff] using Fintype.card_le_of_injective f inj
  intro h
  by_contra! e
  have s (i : active A t) : i.val.val < n := by
    by_contra! b
    have a := i.property
    rw [sigma_eq_mathlib] at a
    exact a.not_ge ((A.singularValues_antitone b).trans e)
  let f : active A t → Fin n := fun i => ⟨i.val.val,s i⟩
  have inj : Function.Injective f :=
    fun _ _ eq => Subtype.ext (Fin.ext (congrArg (fun j : Fin n => j.val) eq))
  exact h.not_ge (by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj)

omit [FiniteDimensional ℂ Z] in
/-- Test on an embedded subspace. -/
theorem lower (A : X →ₗ[ℂ] Y) (J : Z →ₗ[ℂ] X) (inj : Function.Injective J)
    (lt : n < finrank ℂ Z) (b : ∀ x, t * ‖J x‖ ≤ ‖A (J x)‖) :
    t ≤ A.singularValues n := by
  by_contra! h
  have k := count_subspace A (A.singularValues_nonneg n) J.range (by
    rintro _ ⟨x,rfl⟩ nz
    exact (mul_lt_mul_of_pos_right h (norm_pos_iff.mpr nz)).trans_le (b x))
  rw [LinearMap.finrank_range_of_inj inj] at k
  exact (lt_irrefl _ : ¬ A.singularValues n < A.singularValues n)
    ((gt_iff A (A.singularValues_nonneg n)).mpr (lt.trans_le k))

/-- A rank budget from the number of linear equations, even if some
equations are redundant. No inversion of the selected pivot is needed. -/
theorem upper (A : X →ₗ[ℂ] Y) (K : X →ₗ[ℂ] Z) (dim : finrank ℂ Z ≤ n)
    (ht : 0 ≤ t) (b : ∀ x, K x = 0 → ‖A x‖ ≤ t * ‖x‖) :
    A.singularValues n ≤ t := by
  by_contra! h
  let V := strong A t
  have inj : Function.Injective (K.comp V.subtype) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply Subtype.ext
    by_contra e
    exact (strong_gain A t ht x x.property e).not_ge (b x hx)
  have a := Submodule.finrank_le (K.comp V.subtype).range
  rw [LinearMap.finrank_range_of_inj inj] at a
  have e := (gt_iff A ht).mp h
  rw [← count_strong] at e
  exact e.not_ge (a.trans dim)

/-- Realize the bound as a low-rank map in the original coordinates. -/
theorem approximation (A : X →ₗ[ℂ] Y) (h : A.singularValues n ≤ t) :
    ∃ B : X →ₗ[ℂ] Y, finrank ℂ B.range ≤ n ∧ ‖(A-B).toContinuousLinearMap‖ ≤ t := by
  have ht := (A.singularValues_nonneg n).trans h
  let V := kept A t
  let B := V.starProjection.toLinearMap.comp A
  refine ⟨B,?_,ContinuousLinearMap.opNorm_le_bound _ ht ?_⟩
  · have m : B.range ≤ V := by
      rintro _ ⟨x,rfl⟩
      exact (V.orthogonalProjectionOnto (A x)).property
    exact (Submodule.finrank_mono m).trans ((kept_size A t).trans
      (not_lt.mp (fun u => h.not_gt ((gt_iff A ht).mpr u))))
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ht (norm_nonneg _))).mp
  rw [mul_pow]
  exact kept_tail A t x

end Paths
end Chirp
#print axioms Chirp.Paths.gt_iff
#print axioms Chirp.Paths.lower
#print axioms Chirp.Paths.upper
#print axioms Chirp.Paths.approximation
