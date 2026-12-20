import Assembly

open Forecast Module Submodule
noncomputable section
namespace Chirp
variable {ι : Type} [Fintype ι] {U V : ι → Type}
  [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℂ (U i)]
  [∀ i, FiniteDimensional ℂ (U i)]
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
  [∀ i, FiniteDimensional ℂ (V i)]

def pathSum (B : ∀ i, U i →ₗ[ℂ] V i) : PiLp 2 U →ₗ[ℂ] PiLp 2 V where
  toFun x := WithLp.toLp 2 (fun i => B i (x i))
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

theorem pathSum_count (B : ∀ i, U i →ₗ[ℂ] V i) {t : ℝ} (ht : 0 ≤ t) :
    Fintype.card (active (pathSum B) t) = ∑ i, Fintype.card (active (B i) t) := by
  let W := fun i => strong (B i) t
  have dim : finrank ℂ (∀ i, W i) = ∑ i, Fintype.card (active (B i) t) := by
    rw [finrank_pi_fintype]; simp only [W,count_strong]
  rw [← dim]
  apply le_antisymm
  · let S := strong (pathSum B) t
    let T : S →ₗ[ℂ] (∀ i, W i) := LinearMap.pi fun i =>
      (W i).orthogonalProjectionOnto.toLinearMap.comp
        ((PiLp.projₗ 2 U i).comp S.subtype)
    rw [← count_strong]
    apply LinearMap.finrank_le_finrank_of_injective (f := T)
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x h
    by_contra nz
    have g := strong_gain (pathSum B) t ht x.val x.property (fun e => nz (Subtype.ext e))
    have le : ‖pathSum B x.val‖^2 ≤ (t * ‖x.val‖)^2 := by
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      apply weak_gain (B i) t (x.val i)
      apply (W i).starProjection_apply_eq_zero_iff.mp
      rw [starProjection_apply]
      change ((T x i : W i) : U i) = 0
      rw [h]; rfl
    exact (not_lt.mpr le) (pow_lt_pow_left₀ g (by positivity) (by decide))
  · let T : (∀ i, W i) →ₗ[ℂ] PiLp 2 U :=
      (PiLp.continuousLinearEquiv 2 ℂ U).symm.toLinearEquiv.toLinearMap.comp
        (LinearMap.pi fun i => (W i).subtype.comp (LinearMap.proj i))
    have inj : Function.Injective T := by
      intro x y h
      funext i
      exact Subtype.ext (congrArg (fun z : PiLp 2 U => z i) h)
    rw [← LinearMap.finrank_range_of_inj inj]
    apply count_subspace _ ht
    rintro _ ⟨x,rfl⟩ nz
    have exists_i : ∃ i, (x i).val ≠ 0 := by
      by_contra! h
      exact nz (PiLp.ext fun i => h i)
    suffices h : (t * ‖T x‖)^2 < ‖pathSum B (T x)‖^2 by
      exact lt_of_not_ge fun e => (not_lt.mpr (pow_le_pow_left₀ (norm_nonneg _) e 2)) h
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    have g (i : ι) (hn : (x i).val ≠ 0) :
        t^2 * ‖(x i).val‖^2 < ‖B i (x i).val‖^2 := by
      rw [← mul_pow]
      exact pow_lt_pow_left₀ (strong_gain (B i) t ht _ (x i).property hn)
        (by positivity) (by decide)
    apply Finset.sum_lt_sum
    · intro i _
      change t^2 * ‖(x i).val‖^2 ≤ ‖B i (x i).val‖^2
      by_cases h : (x i).val = 0
      · simp [h]
      exact (g i h).le
    · obtain ⟨i,hi⟩ := exists_i
      exact ⟨i,Finset.mem_univ _,g i hi⟩

variable {X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]

/-- Two strict-count comparisons from the localized column relation in A.4. -/
theorem path_transfer (A : X →ₗ[ℂ] Y) (B : ∀ i, U i →ₗ[ℂ] V i)
    (J : PiLp 2 U →ₗᵢ[ℂ] X) (L : PiLp 2 V →ₗᵢ[ℂ] Y)
    (F G : PiLp 2 U →ₗ[ℂ] Y) {t δ : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ δ)
    (eq : ∀ u, A (J u) = L (pathSum B u) + F u + G u)
    (small : ∀ u, ‖G u‖ ≤ δ * ‖u‖) :
    let r := finrank ℂ F.range + (finrank ℂ X - finrank ℂ (PiLp 2 U))
    (∑ i, Fintype.card (active (B i) (t+δ))) ≤ Fintype.card (active A t) + r ∧
    Fintype.card (active A (t+δ)) ≤ (∑ i, Fintype.card (active (B i) t)) + r := by
  obtain ⟨R,D,he,hr,hD⟩ := assemble A J L (pathSum B) F G hd eq small
  have err : ∀ x, R x = 0 → ‖A x - embedded J L (pathSum B) x‖ ≤ δ * ‖x‖ := by
    intro x hx
    rw [he, LinearMap.add_apply, LinearMap.add_apply, hx, add_zero, add_sub_cancel_left]
    exact hD x
  have h₁ := interlace A _ R ht hd err
  have h₂ := interlace (embedded J L (pathSum B)) A R ht hd
    (fun x hx => by rw [norm_sub_rev]; exact err x hx)
  rw [embedded_count J L _ ht, pathSum_count B ht] at h₁
  rw [embedded_count J L _ (add_nonneg ht hd), pathSum_count B (add_nonneg ht hd)] at h₂
  dsimp only
  constructor <;> omega

end Chirp
#print axioms Chirp.pathSum_count
#print axioms Chirp.path_transfer
