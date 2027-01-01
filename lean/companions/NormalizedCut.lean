import LagModulation

open MeasureTheory Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
open Expansion

variable {H : ℕ} {α η : ℝ} {k : ℕ}

lemma rotate_add (α : ℝ) (A B : Window H →ₗ[ℂ] Window H) :
    rotateCut α (A+B) = rotateCut α A + rotateCut α B := by
  apply LinearMap.ext
  intro x
  simp only [rotateCut,embedded,LinearMap.comp_apply,LinearMap.add_apply,map_add]

lemma rotate_embedded {U V : Type}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (α : ℝ) (X : U →ₗᵢ[ℂ] Window H) (Y : V →ₗᵢ[ℂ] Window H) (M : U →ₗ[ℂ] V) :
    rotateCut α (embedded X Y M) =
      embedded ((twist α 0 H).comp X) ((twist α (-1) H).comp Y) M := by
  unfold rotateCut embedded
  rw [show ((twist α 0 H).comp X).toLinearMap =
    (twist α 0 H).toLinearMap.comp X.toLinearMap from rfl,LinearMap.adjoint_comp]
  rfl

lemma rotate_rank (α : ℝ) (K : Window H →ₗ[ℂ] Window H) :
    finrank ℂ (rotateCut α K).range ≤ finrank ℂ K.range := by
  unfold rotateCut embedded
  exact (Edit.post_rank _ _).trans (Submodule.finrank_mono
    (LinearMap.range_comp_le_range _ K))

lemma rotate_norm (α : ℝ) (E : Window H →ₗ[ℂ] Window H) :
    ‖(rotateCut α E).toContinuousLinearMap‖ ≤ ‖E.toContinuousLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  let z := LinearMap.adjoint (twist α 0 H).toLinearMap x
  change ‖twist α (-1) H (E z)‖ ≤ _
  rw [LinearIsometry.norm_map]
  exact (E.toContinuousLinearMap.le_opNorm z).trans
    (mul_le_mul_of_nonneg_left (adj_contract (twist α 0 H) x) (norm_nonneg _))

/-- The identical direct sum in the normalized coordinates of Appendix A.
Only the embeddings and the two error maps change. -/
theorem Plan.normalized_tight (P : Plan α k) {l u : ℝ} {c : ℝ → ℂ}
    (good : P.Good η) (R : ReturnBand α k c l u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ H : ℕ in atTop, P.Ready H ∧
      ∃ (X : P.Space H 0 →ₗᵢ[ℂ] Window H) (Y : P.Space H (-1) →ₗᵢ[ℂ] Window H)
        (K E : Window H →ₗ[ℂ] Window H),
        sampled H (normalizedTap α k c H) = embedded X Y (P.paths H c) + K + E ∧
        (finrank ℂ K.range:ℝ) < η*H ∧
        ‖E.toContinuousLinearMap‖ ≤ C/(H:ℝ)^(k+2) := by
  obtain ⟨C,hc,t⟩ := P.tight good R
  refine ⟨C,hc,?_⟩
  filter_upwards [t] with H d
  obtain ⟨h,X,Y,K,E,eq,r,e⟩ := d
  refine ⟨h,(twist α 0 H).comp X,(twist α (-1) H).comp Y,rotateCut α K,rotateCut α E,
    ?_,(Nat.cast_le.mpr (rotate_rank α K)).trans_lt r,(rotate_norm α E).trans e⟩
  rw [rotate_sampled,eq,rotate_add,rotate_add,rotate_embedded]

theorem normalized_A1 (ha : 0 < α) (ht : α < 1) (k : ℕ) (he : 0 < η) :
    ∃ P : Plan α k, P.Good η ∧ P.omitted < η ∧
      ∀ (c : ℝ → ℂ) (l u : ℝ), ReturnBand α k c l u →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ H : ℕ in atTop, P.Ready H ∧
        ∃ (X : P.Space H 0 →ₗᵢ[ℂ] Window H) (Y : P.Space H (-1) →ₗᵢ[ℂ] Window H)
          (K E : Window H →ₗ[ℂ] Window H),
          sampled H (normalizedTap α k c H) = embedded X Y (P.paths H c) + K + E ∧
          (finrank ℂ K.range:ℝ) < η*H ∧
          ‖E.toContinuousLinearMap‖ ≤ C/(H:ℝ)^(k+2) := by
  obtain ⟨P,g⟩ := plan_exists ha ht k he
  exact ⟨P,g,P.coverage g,fun _ _ _ R => P.normalized_tight g R⟩

end Rect
end Chirp
#print axioms Chirp.Rect.rotate_embedded
#print axioms Chirp.Rect.rotate_rank
#print axioms Chirp.Rect.rotate_norm
#print axioms Chirp.Rect.Plan.normalized_tight
#print axioms Chirp.Rect.normalized_A1
