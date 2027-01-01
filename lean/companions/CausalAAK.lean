import CausalRank

open Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Causal
open ContinuousLinearMap Expansion Paths Counts
open scoped ComplexConjugate
local notation "δ₀" => impulse 0
variable {M N n H : ℕ} {ρ τ : ℝ} {h : ℕ → ℂ}

theorem exact_rank (pad : ∀ j, M < j → h j = 0)
    (s : (hankel M h).singularValues n ≤ 0) : RankAtMost (kernel M h) n := by
  obtain ⟨B,r,b⟩ := Paths.approximation _ s
  have c := norm_eq_zero.mp (le_antisymm b (norm_nonneg _))
  have f : hankel M h = B := by
    apply sub_eq_zero.mp
    apply LinearMap.ext
    intro x
    exact DFunLike.congr_fun c x
  have e : states (kernel M h) ≤ B.range.map (put ahead) := by
    rintro _ ⟨x,rfl⟩
    refine ⟨B (get behind x),⟨_,rfl⟩,?_⟩
    change _ = cross (kernel M h) x
    rw [padded pad,f]
  exact ⟨Submodule.finiteDimensional_of_le e,
    (Submodule.finrank_mono e).trans ((Submodule.finrank_map_le _ _).trans r)⟩

/-- Finite-filter AAK, in the bilateral form used for the realization.
The error extends to the whole lattice with the stated bound. The
approximant has finite Hankel rank, even for repeated singular values.
Index n is zero-based. -/
theorem finite_aak (pad : ∀ j, M < j → h j = 0) (n : ℕ) :
    ∃ E : Op, Laurent E ∧
      (∀ x, ‖E x‖ ≤ (hankel M h).singularValues n * ‖x‖) ∧
      RankAtMost (kernel M h-E) n := by
  rcases lt_or_ge 0 ((hankel M h).singularValues n) with t|t
  · obtain ⟨d,dm,w,q⟩ := exists_short pad t
    have p := make_pair pad q
    obtain ⟨E,e,b,a⟩ := p.error t.le
    exact ⟨E,e,b,range_rank pad p t.le q dm e a le_rfl⟩
  refine ⟨0,fun k x => by simp,fun x => ?_,by rw [sub_zero]; exact exact_rank pad t⟩
  rw [zero_apply,norm_zero]
  exact mul_nonneg ((hankel M h).singularValues_nonneg _) (norm_nonneg _)

theorem Cut.aak (c : Cut M h n τ) (pad : ∀ j, M < j → h j = 0) :
    ∃ E : Op, Laurent E ∧ (∀ x, ‖E x‖ ≤ τ * ‖x‖) ∧ RankAtMost (kernel M h-E) n := by
  obtain ⟨E,e,b,r⟩ := finite_aak pad n
  exact ⟨E,e,fun x => (b x).trans (mul_le_mul_of_nonneg_right c.singular (norm_nonneg _)),r⟩

theorem Cut.damped (c : Cut M h n τ) (pad : ∀ j, M < j → h j = 0)
    (hp : 0 < ρ) (hu : ρ < 1) :
    ∃ E : Op, Laurent E ∧ (∀ x, ‖E x‖ ≤ ((ρ^(2*M))⁻¹ * τ) * ‖x‖) ∧
      RankAtMost (kernel M (weight ρ h)-E) n :=
  (c.weighted hp hu.le).aak fun j hj => by rw [weight,pad _ hj,mul_zero]

end Causal
end Chirp
#print axioms Chirp.Causal.exact_rank
#print axioms Chirp.Causal.finite_aak
#print axioms Chirp.Causal.Cut.aak
#print axioms Chirp.Causal.Cut.damped
