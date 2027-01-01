import CutBounds
import Mathlib.Tactic

open Forecast Module Submodule
namespace Chirp
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [FiniteDimensional ℂ X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  [FiniteDimensional ℂ Y]

/-- Variational lower bound with strict threshold. -/
theorem count_subspace (B : X →ₗ[ℂ] Y) {t : ℝ} (ht : 0 ≤ t) (V : Submodule ℂ X)
    (gain : ∀ x ∈ V, x ≠ 0 → t * ‖x‖ < ‖B x‖) :
    finrank ℂ V ≤ Fintype.card (active B t) := by
  let U := strong B t
  have h : V ⊓ Uᗮ = ⊥ := by
    apply (V ⊓ Uᗮ).eq_bot_iff.mpr
    intro x hx
    by_contra nz
    have a := gain x hx.1 nz
    have b := weak_gain B t x hx.2
    rw [← mul_pow] at b
    exact (not_lt.mpr b) (pow_lt_pow_left₀ a (by positivity) (by decide))
  have hd := finrank_sup_add_finrank_inf_eq V Uᗮ
  rw [finrank_eq_zero.mpr h] at hd
  have hu := U.finrank_add_finrank_orthogonal
  have hv := (V ⊔ Uᗮ).finrank_le
  rw [← count_strong]
  change finrank ℂ V ≤ finrank ℂ U
  omega

/-- On the kernel of K the error costs at most δ in gain.
The discarded dimension is bounded by rank K. -/
theorem interlace (A B K : X →ₗ[ℂ] Y) {t δ : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ δ)
    (err : ∀ x, K x = 0 → ‖A x - B x‖ ≤ δ * ‖x‖) :
    Fintype.card (active A (t+δ)) ≤ Fintype.card (active B t) + finrank ℂ K.range := by
  let U := strong A (t+δ)
  have h : finrank ℂ (U ⊓ K.ker : Submodule ℂ X) ≤ Fintype.card (active B t) := by
    apply count_subspace B ht
    intro x hx nz
    have g := strong_gain A (t+δ) (add_nonneg ht hd) x hx.1 nz
    have e := err x hx.2
    linarith [norm_sub_norm_le (A x) (B x)]
  rw [← count_strong]
  change finrank ℂ U ≤ _
  have h1 := finrank_sup_add_finrank_inf_eq U K.ker
  have h2 := K.finrank_range_add_finrank_ker
  have h3 := (U ⊔ K.ker).finrank_le
  omega

open Filter Topology in
theorem full_count (B : X →ₗ[ℂ] Y) {t : ℝ} (ht : 0 ≤ t) :
    Fintype.card (active B t) = finrank ℂ X ↔ ∃ r > t, ∀ x, r * ‖x‖ ≤ ‖B x‖ := by
  constructor
  · intro h
    have top := eq_top_of_finrank_eq ((count_strong B t).trans h)
    have near : ∀ᶠ r in 𝓝[>] t, ∀ i : active B t, r < sigma B i.val :=
      eventually_all.mpr fun i => (eventually_lt_nhds i.property).filter_mono nhdsWithin_le_nhds
    obtain ⟨r,hr,hi⟩ := ((show ∀ᶠ r in 𝓝[>] t, t < r from self_mem_nhdsWithin).and near).exists
    have sub : strong B t ≤ strong B r := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact strong_mem B r _ (hi i)
    refine ⟨r,hr,fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    exact (strong_gain B r (ht.trans hr.le) x (sub (by rw [top]; trivial)) hx).le
  · rintro ⟨r,hr,g⟩
    have h := count_subspace B ht ⊤ fun x _ h =>
      (mul_lt_mul_of_pos_right hr (norm_pos_iff.mpr h)).trans_le (g x)
    rw [finrank_top] at h
    exact le_antisymm (by rw [← count_strong]; exact finrank_le _) h

end Chirp
#print axioms Chirp.full_count
#print axioms Chirp.count_subspace
#print axioms Chirp.interlace
