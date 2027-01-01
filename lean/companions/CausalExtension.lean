import CausalShift

open Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Causal
open ContinuousLinearMap
open scoped ComplexConjugate
local notation "δ₀" => impulse 0

variable {U V : Op} {t : ℝ}

/-- Adjoin the orthogonal complement, even if V has nonclosed range. -/
def augmented (V : Op) :=
  V.toLinearMap.coprod (LinearMap.range V.toLinearMap)ᗮ.subtype

theorem augmented_dense (V : Op) : DenseRange (augmented V) := by
  have d : (LinearMap.range (augmented V)).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff,eq_bot_iff]
    intro z hz
    have a := (Submodule.mem_orthogonal _ _).mp hz
    have s : z ∈ (LinearMap.range V.toLinearMap)ᗮ := by
      apply (Submodule.mem_orthogonal _ _).mpr
      rintro _ ⟨x,rfl⟩
      exact a _ ⟨(x,0),by simp [augmented]⟩
    have b := a z ⟨(0,⟨z,s⟩),by simp [augmented]⟩
    exact inner_self_eq_zero.mp b
  intro z
  change z ∈ (LinearMap.range (augmented V)).topologicalClosure
  rw [d]
  trivial

lemma augmented_bound (V : Op) (p : Lattice × ↥(LinearMap.range V.toLinearMap)ᗮ) :
    ‖V p.1‖ ≤ ‖augmented V p‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have o : ⟪V p.1,p.2.val⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp p.2.property _ ⟨p.1,rfl⟩
  change _ ≤ ‖V p.1+p.2.val‖^2
  rw [sq,sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ o]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

lemma Laurent.orthogonal (v : Laurent V) (k : ℤ)
    (z : ↥(LinearMap.range V.toLinearMap)ᗮ) :
    S k z.val ∈ (LinearMap.range V.toLinearMap)ᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  rintro _ ⟨x,rfl⟩
  change ⟪V x,S k z.val⟫_ℂ = 0
  rw [← adjoint_inner_left,shift_adjoint,← v]
  exact (Submodule.mem_orthogonal _ _).mp z.property _ ⟨S (-k) x,rfl⟩

/-- Factor two Laurent operators through each other under a norm bound.
On the orthogonal complement the extension is set to zero. -/
theorem factor (u : Laurent U) (v : Laurent V) (ht : 0 ≤ t)
    (b : ∀ x, ‖U x‖ ≤ t*‖V x‖) :
    ∃ E : Op, Laurent E ∧ (∀ y, ‖E y‖ ≤ t*‖y‖) ∧ ∀ x, E (V x) = U x := by
  let W := (LinearMap.range V.toLinearMap)ᗮ
  let F := U.toLinearMap.comp (LinearMap.fst ℂ Lattice W)
  have r (p : Lattice × W) : ‖F p‖ ≤ t*‖augmented V p‖ :=
    (b p.1).trans (mul_le_mul_of_nonneg_left (augmented_bound V p) ht)
  let E := F.extendOfNorm (augmented V)
  have h (x : Lattice) (z : W) : E (V x+z.val) = U x :=
    LinearMap.extendOfNorm_eq (augmented_dense V) ⟨t,r⟩ (x,z)
  refine ⟨E,?_,LinearMap.norm_extendOfNorm_apply_le (augmented_dense V) t r,?_⟩
  · intro k
    apply congrFun
    apply (augmented_dense V).equalizer (E.continuous.comp (S k).continuous)
      ((S k).continuous.comp E.continuous)
    funext p
    change E (S k (V p.1+p.2.val)) = S k (E (V p.1+p.2.val))
    rw [h,map_add,← v,← u]
    exact h _ ⟨_,v.orthogonal k p.2⟩
  · intro x
    simpa using h x 0

end Causal
end Chirp
#print axioms Chirp.Causal.augmented_dense
#print axioms Chirp.Causal.augmented_bound
#print axioms Chirp.Causal.factor
