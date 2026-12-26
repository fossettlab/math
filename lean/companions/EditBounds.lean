import GuardedPackets

open MeasureTheory Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
open Expansion

variable {U V W : Type}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The finite-dimensional input may depend on H. The output can be the
entire lattice. The same constant pays for the rank and gain bounds. -/
def Edit (H p : ℕ) (C : ℝ) (T : U →ₗ[ℂ] V) : Prop :=
  0 ≤ C ∧ ∃ R : U →ₗ[ℂ] V,
    (finrank ℂ R.range : ℝ) ≤ C * (Real.sqrt H + 1) ∧
    ∀ x, ‖T x - R x‖ ≤ C/(H:ℝ)^p * ‖x‖

namespace Edit
variable {C B : ℝ} {p H : ℕ} {T S : U →ₗ[ℂ] V}

omit [FiniteDimensional ℂ U] in
lemma of_bounds (hc : 0 ≤ C) (B : ℝ) (R : U →ₗ[ℂ] V)
    (r : (finrank ℂ R.range : ℝ) ≤ B * (Real.sqrt H + 1))
    (e : ∀ x, ‖T x - R x‖ ≤ C/(H:ℝ)^p * ‖x‖) :
    Edit H p (max B C) T := by
  refine ⟨hc.trans (le_max_right _ _),R,r.trans ?_,fun x => (e x).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)) (norm_nonneg _)

lemma zero (H p : ℕ) : Edit H p 0 (0 : U →ₗ[ℂ] V) :=
  ⟨le_rfl,0,by simp,fun _ => by simp⟩

lemma rank_add (F G : U →ₗ[ℂ] V) :
    finrank ℂ (F+G).range ≤ finrank ℂ F.range + finrank ℂ G.range := by
  have inc : F.ker ⊓ G.ker ≤ (F+G).ker := by
    intro x hx
    change F x + G x = 0
    rw [show F x = 0 from hx.1,show G x = 0 from hx.2,add_zero]
  have := Submodule.finrank_mono inc
  have k := Submodule.finrank_sup_add_finrank_inf_eq F.ker G.ker
  have l := (F.ker ⊔ G.ker).finrank_le
  have u := F.finrank_range_add_finrank_ker
  have v := G.finrank_range_add_finrank_ker
  have w := (F+G).finrank_range_add_finrank_ker
  omega

theorem add (h : Edit H p C T) (g : Edit H p B S) : Edit H p (C+B) (T+S) := by
  obtain ⟨c,F,r,f⟩ := h
  obtain ⟨b,G,s,g⟩ := g
  refine ⟨add_nonneg c b,F+G,?_,?_⟩
  · rw [add_mul]
    apply (Nat.cast_le.mpr (rank_add F G)).trans
    rw [Nat.cast_add]
    exact add_le_add r s
  intro x
  rw [LinearMap.add_apply,LinearMap.add_apply,add_sub_add_comm,add_div,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (f x) (g x))

theorem sum {ι : Type} (s : Finset ι) (C : ι → ℝ) (f : ι → U →ₗ[ℂ] V)
    (h : ∀ i ∈ s, Edit H p (C i) (f i)) :
    Edit H p (∑ i ∈ s, C i) (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (U := U) (V := V) H p)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma post_rank (F : V →ₗ[ℂ] W) (R : U →ₗ[ℂ] V) :
    finrank ℂ (F.comp R).range ≤ finrank ℂ R.range := by
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

theorem post (h : Edit H p C T) (F : V →ₗ[ℂ] W) (b : ∀ v, ‖F v‖ ≤ ‖v‖) :
    Edit H p C (F.comp T) := by
  obtain ⟨c,R,r,e⟩ := h
  refine ⟨c,F.comp R,(Nat.cast_le.mpr (post_rank _ _)).trans r,?_⟩
  intro x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← map_sub]
  exact (b _).trans (e x)

/-- Spend one order *only* on an error followed by a growing operator. -/
theorem grow (h : Edit H (p+1) C T) (F : V →ₗ[ℂ] W) (hh : 0 < H)
    (hb : 0 ≤ B) (b : ∀ v, ‖F v‖ ≤ B * H * ‖v‖) :
    Edit H p (max C (B*C)) (F.comp T) := by
  obtain ⟨c,R,r,e⟩ := h
  apply of_bounds (mul_nonneg hb c) C (F.comp R) ((Nat.cast_le.mpr (post_rank _ _)).trans r)
  intro x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← map_sub]
  apply ((b _).trans (mul_le_mul_of_nonneg_left (e x) (by positivity))).trans_eq
  rw [pow_succ]
  field_simp

theorem pre (h : Edit H p C T) (F : W →ₗ[ℂ] U) (hb : 0 ≤ B)
    (b : ∀ x, ‖F x‖ ≤ B * ‖x‖) : Edit H p (max C (C*B)) (T.comp F) := by
  obtain ⟨c,R,r,e⟩ := h
  have inc : (R.comp F).range ≤ R.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨F x,rfl⟩
  apply of_bounds (mul_nonneg c hb) C (R.comp F) ((Nat.cast_le.mpr
    (Submodule.finrank_mono inc)).trans r)
  intro x
  apply ((e (F x)).trans (mul_le_mul_of_nonneg_left (b x) (by positivity))).trans_eq
  ring

theorem restrict (h : Edit H p C T) (F : W →ₗ[ℂ] U) (b : ∀ x, ‖F x‖ ≤ ‖x‖) :
    Edit H p C (T.comp F) := by
  simpa using h.pre F zero_le_one (by simpa using b)

end Edit

end Rect
end Chirp
#print axioms Chirp.Rect.Edit.sum
#print axioms Chirp.Rect.Edit.grow
#print axioms Chirp.Rect.Edit.pre
