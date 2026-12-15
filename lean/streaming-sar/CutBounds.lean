import SpectralCut

namespace Forecast
open Module Finset Submodule
open scoped InnerProductSpace
noncomputable section
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [FiniteDimensional ℂ X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  [FiniteDimensional ℂ Y] (J : X →ₗ[ℂ] Y)

theorem strong_gain (τ : ℝ) (ht : 0 ≤ τ) (x : X) (hx : x ∈ strong J τ) (nz : x ≠ 0) :
    τ * ‖x‖ < ‖J x‖ := by
  have supported (i : Index X) (hi : ⟪basisR J i, x⟫_ℂ ≠ 0) : τ < sigma J i := by
    by_contra bad
    apply hi
    clear hi nz
    unfold strong at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact (basisR J).orthonormal.2 (show i ≠ j.val from fun eq => bad (eq.symm ▸ j.property))
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
    | smul a _ _ h => rw [inner_smul_right, h, mul_zero]
  have exists_i : ∃ i : Index X, ⟪basisR J i, x⟫_ℂ ≠ 0 := by
    by_contra! h
    have hsum := (basisR J).sum_sq_norm_inner_right x
    simp [h] at hsum
    exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr nz)) hsum.symm
  suffices (τ * ‖x‖)^2 < ‖J x‖^2 by
    by_contra! le
    exact (not_lt_of_ge (pow_le_pow_left₀ (norm_nonneg _) le 2)) this
  rw [mul_pow, cut_energy, ← (basisR J).sum_sq_norm_inner_right x, mul_sum]
  apply Finset.sum_lt_sum
  · intro i _
    by_cases hi : ⟪basisR J i, x⟫_ℂ = 0
    · simp [hi]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht (supported i hi).le 2) (sq_nonneg _)
  · obtain ⟨i, hi⟩ := exists_i
    have h := supported i hi
    exact ⟨i, mem_univ _, mul_lt_mul_of_pos_right (by nlinarith) (pow_pos (norm_pos_iff.mpr hi) 2)⟩

def kept (τ : ℝ) := (strong J τ).map J

theorem kept_size (τ : ℝ) : finrank ℂ (kept J τ) ≤ Fintype.card (active J τ) := by
  rw [← count_strong]
  exact Submodule.finrank_map_le J _

theorem kept_tail (τ : ℝ) (x : X) :
    ‖J x - ((kept J τ).orthogonalProjectionOnto (J x) : Y)‖^2 ≤ τ^2 * ‖x‖^2 := by
  let U := strong J τ
  have hv : J (U.starProjection x) ∈ kept J τ :=
    ⟨U.starProjection x, (U.orthogonalProjectionOnto x).property, rfl⟩
  have hm : ‖J x - (kept J τ).starProjection (J x)‖ ≤ ‖J x - J (U.starProjection x)‖ := by
    rw [starProjection_minimal]
    exact ciInf_le (f := fun a : kept J τ => ‖J x - (a : Y)‖)
      ⟨0, by rintro _ ⟨a,rfl⟩; exact norm_nonneg _⟩ ⟨_,hv⟩
  have hr := Uᗮ.norm_starProjection_apply_le x
  rw [starProjection_orthogonal_val] at hr
  rw [← map_sub] at hm
  exact (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans
    ((weak_gain J τ _ (U.sub_starProjection_mem_orthogonal x)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr 2) (sq_nonneg _)))

#print axioms strong_gain
#print axioms kept_size
#print axioms kept_tail
end
end Forecast
