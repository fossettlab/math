import PathSum
import Replacement

open Forecast Module Submodule
noncomputable section
namespace Chirp
variable {U V X Y : Type}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]


omit [FiniteDimensional ℂ U] in
lemma cost_sub (F G : U →ₗ[ℂ] Y) :
    finrank ℂ (F-G).range ≤ finrank ℂ F.range + finrank ℂ G.range := by
  have h : (F-G).range ≤ F.range ⊔ G.range := by
    rintro _ ⟨x,rfl⟩
    exact sub_mem (mem_sup_left (LinearMap.mem_range_self F x))
      (mem_sup_right (LinearMap.mem_range_self G x))
  have a := finrank_mono h
  have b := finrank_sup_add_finrank_inf_eq F.range G.range
  omega

/-- Finite form of (A.1) given raw synthesis estimates, before orthogonalization.
The explicit transport error d is never multiplied by a. -/
theorem reduction (A : X →ₗ[ℂ] Y) (M : U →ₗ[ℂ] V)
    (P : U →ₗ[ℂ] X) (Q : V →ₗ[ℂ] Y)
    (hP : finrank ℂ U ≤ finrank ℂ X) (hQ : finrank ℂ V ≤ finrank ℂ Y)
    (K : U →ₗ[ℂ] U) (L : V →ₗ[ℂ] V) (F : U →ₗ[ℂ] Y)
    {a m e f d : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) (he : 0 ≤ e) (hf : 0 ≤ f) (hd : 0 ≤ d)
    (ba : ∀ x, ‖A x‖ ≤ a * ‖x‖) (bm : ∀ x, ‖M x‖ ≤ m * ‖x‖)
    (gp : ∀ u, K u = 0 → ‖LinearMap.adjoint P (P u) - u‖ ≤ e * ‖u‖)
    (gq : ∀ v, L v = 0 → ‖LinearMap.adjoint Q (Q v) - v‖ ≤ f * ‖v‖)
    (col : ∀ u, ‖A (P u) - Q (M u) - F u‖ ≤ d * ‖u‖) :
    ∃ (J : U →ₗᵢ[ℂ] X) (W : V →ₗᵢ[ℂ] Y) (R D : X →ₗ[ℂ] Y),
      A = embedded J W M + R + D ∧
      finrank ℂ R.range ≤ (finrank ℂ X - finrank ℂ U) + finrank ℂ F.range +
        finrank ℂ K.range + finrank ℂ L.range ∧
      ∀ x, ‖D x‖ ≤ (d + a*e + f*m) * ‖x‖ := by
  obtain ⟨J,S,T,ep,rp,sp⟩ := replace_isometry P hP K he gp
  obtain ⟨W,H,I,eq,rq,sq⟩ := replace_isometry Q hQ L hf gq
  let B := F - A.comp S - (-H).comp M
  let C := A.comp P - Q.comp M - F - A.comp T + I.comp M
  have rel (u : U) : A (J u) = W (M u) + B u + C u := by
    have p : P u - J u = S u + T u := DFunLike.congr_fun ep u
    have q : Q (M u) - W (M u) = H (M u) + I (M u) := DFunLike.congr_fun eq (M u)
    change A (J u) = W (M u) + (F u - A (S u) - -H (M u)) +
      (A (P u) - Q (M u) - F u - A (T u) + I (M u))
    rw [show P u = S u + T u + J u from sub_eq_iff_eq_add.mp p,
        show Q (M u) = H (M u) + I (M u) + W (M u) from sub_eq_iff_eq_add.mp q,
        map_add, map_add]
    abel
  have sm (u : U) : ‖C u‖ ≤ (d+a*e+f*m)*‖u‖ := by
    change ‖A (P u) - Q (M u) - F u - A (T u) + I (M u)‖ ≤ _
    rw [add_mul, add_mul, mul_assoc a, mul_assoc f]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (col u) ((ba _).trans
        (mul_le_mul_of_nonneg_left (sp u) ha))))
      ((sq _).trans (mul_le_mul_of_nonneg_left (bm u) hf)))
  obtain ⟨R,D,er,rr,sd⟩ := assemble A J W M B C (by positivity) rel sm
  refine ⟨J,W,R,D,er,?_,sd⟩
  have r₁ := cost_sub F (A.comp S)
  have r₂ := cost_sub (F - A.comp S) ((-H).comp M)
  have r₃ : finrank ℂ (A.comp S).range ≤ finrank ℂ S.range := by
    rw [LinearMap.range_comp]; exact finrank_map_le _ _
  have r₄ : finrank ℂ ((-H).comp M).range ≤ finrank ℂ H.range := by
    apply finrank_mono
    rintro _ ⟨x,rfl⟩
    exact ⟨-M x, by simp⟩
  unfold B at rr
  omega

end Chirp
#print axioms Chirp.reduction
