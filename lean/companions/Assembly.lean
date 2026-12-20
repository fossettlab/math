import Interlace

open Forecast Module Submodule
noncomputable section
namespace Chirp
variable {U V X Y : Type}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]

lemma left_iso (J : U →ₗᵢ[ℂ] X) (x : U) :
    LinearMap.adjoint J.toLinearMap (J x) = x := by
  apply ext_inner_left ℂ
  intro y
  rw [LinearMap.adjoint_inner_right]
  exact J.inner_map_map y x

lemma adj_contract (J : U →ₗᵢ[ℂ] X) (x : X) :
    ‖LinearMap.adjoint J.toLinearMap x‖ ≤ ‖x‖ := by
  let y := LinearMap.adjoint J.toLinearMap x
  have h := norm_inner_le_norm (𝕜 := ℂ) (J.toLinearMap y) x
  rw [← LinearMap.adjoint_inner_right] at h
  change ‖inner ℂ y y‖ ≤ ‖J y‖ * ‖x‖ at h
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), J.norm_map] at h
  change ‖y‖ ≤ _
  nlinarith [norm_nonneg x, norm_nonneg y]

def embedded (J : U →ₗᵢ[ℂ] X) (L : V →ₗᵢ[ℂ] Y) (M : U →ₗ[ℂ] V) :=
  L.toLinearMap.comp (M.comp (LinearMap.adjoint J.toLinearMap))

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ Y] in
theorem assemble (A : X →ₗ[ℂ] Y) (J : U →ₗᵢ[ℂ] X) (L : V →ₗᵢ[ℂ] Y)
    (M : U →ₗ[ℂ] V) (F G : U →ₗ[ℂ] Y)
    {δ : ℝ} (hd : 0 ≤ δ)
    (eq : ∀ u, A (J u) = L (M u) + F u + G u)
    (small : ∀ u, ‖G u‖ ≤ δ * ‖u‖) :
    ∃ R D : X →ₗ[ℂ] Y, A = embedded J L M + R + D ∧
      finrank ℂ R.range + finrank ℂ U ≤ finrank ℂ X + finrank ℂ F.range ∧
      ∀ x, ‖D x‖ ≤ δ * ‖x‖ := by
  let D := G.comp (LinearMap.adjoint J.toLinearMap)
  let R := A - embedded J L M - D
  refine ⟨R,D,by unfold R; abel,?_,fun x =>
    (small _).trans (mul_le_mul_of_nonneg_left (adj_contract J x) hd)⟩
  let T := J.toLinearMap.comp F.ker.subtype
  have sub : T.range ≤ R.ker := by
    rintro _ ⟨u,rfl⟩
    change A (J u.val) - L (M (LinearMap.adjoint J.toLinearMap (J u.val))) -
      G (LinearMap.adjoint J.toLinearMap (J u.val)) = 0
    rw [left_iso, eq, show F u.val = 0 from u.property]; abel
  have le := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj (show Function.Injective T from
    J.injective.comp F.ker.subtype_injective)] at le
  have a := F.finrank_range_add_finrank_ker
  have b := R.finrank_range_add_finrank_ker
  omega

theorem compress_count (A : X →ₗ[ℂ] Y) (M : U →ₗ[ℂ] V) (T : X →ₗ[ℂ] U)
    {t : ℝ} (ht : 0 ≤ t) (small : ∀ x, ‖T x‖ ≤ ‖x‖)
    (dom : ∀ x, ‖A x‖ ≤ ‖M (T x)‖) :
    Fintype.card (active A t) ≤ Fintype.card (active M t) := by
  let B := T.comp (strong A t).subtype
  have g (x : strong A t) (h : x ≠ 0) : t * ‖x.val‖ < ‖M (B x)‖ :=
    (strong_gain A t ht x.val x.property (fun e => h (Subtype.ext e))).trans_le (dom _)
  have inj : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x e
    by_contra h
    have a := g x h
    rw [e,map_zero,norm_zero] at a
    exact (not_lt.mpr (mul_nonneg ht (norm_nonneg _))) a
  rw [← count_strong, ← LinearMap.finrank_range_of_inj inj]
  apply count_subspace M ht
  rintro _ ⟨x,rfl⟩ hx
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (small x.val) ht)
    (g x (fun e => hx (by rw [e,map_zero])))

theorem embedded_count (J : U →ₗᵢ[ℂ] X) (L : V →ₗᵢ[ℂ] Y) (M : U →ₗ[ℂ] V)
    {t : ℝ} (ht : 0 ≤ t) :
    Fintype.card (active (embedded J L M) t) = Fintype.card (active M t) := by
  apply le_antisymm
  · apply compress_count _ _ _ ht (adj_contract J)
    intro x
    exact (L.norm_map _).le
  · apply compress_count _ _ J.toLinearMap ht (fun x => (J.norm_map x).le)
    intro x
    change ‖M x‖ ≤ ‖L (M (LinearMap.adjoint J.toLinearMap (J x)))‖
    rw [L.norm_map,left_iso]

end Chirp
#print axioms Chirp.assemble
#print axioms Chirp.embedded_count
