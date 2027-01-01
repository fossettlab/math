import SphereObstruction

open Set Filter Topology Module
open scoped Classical
noncomputable section
namespace Chirp
namespace Sphere
open Forecast
variable {n N : ℕ} [NeZero n]

/-- Resolve ties by a function of the absolute values alone, so negating
the entire vector preserves the selected index. -/
def chooseMax (w : Fin n → ℝ) : Fin n :=
  Classical.choose (Finset.exists_max_image Finset.univ w Finset.univ_nonempty)

def idx (w : Fin n → ℝ) := chooseMax (fun i => |w i|)

lemma idx_norm (w : Fin n → ℝ) : |w (idx w)| = ‖w‖ := by
  apply le_antisymm (norm_le_pi_norm w _)
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
  intro i
  exact (Classical.choose_spec (Finset.exists_max_image Finset.univ
    (fun j => |w j|) Finset.univ_nonempty)).2 i (Finset.mem_univ _)

def tag (w : Fin n → ℝ) : Label n := (idx w,decide (0 < w (idx w)))

lemma tag_neg {w : Fin n → ℝ} (h : w ≠ 0) : tag (-w) = flip (tag w) := by
  have e : idx (-w) = idx w := by simp [idx]
  have a := norm_pos_iff.mpr h
  rw [← idx_norm] at a
  rcases lt_or_gt_of_ne (abs_pos.mp a) with l|l
  · simp [tag,flip,e,l,not_lt.mpr l.le]
  · simp [tag,flip,e,l,not_lt.mpr l.le]

lemma tag_close {w z : Fin n → ℝ} (h : dist w z < ‖w‖) (b : (tag w).1 = (tag z).1) :
    tag w = tag z := by
  change idx w = idx z at b
  rw [dist_eq_norm,← idx_norm w] at h
  have u := (norm_le_pi_norm (w-z) (idx w)).trans_lt h
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_lt] at u
  have q : 0 < w (idx w) ↔ 0 < z (idx w) := by
    rcases le_total 0 (w (idx w)) with l|l
    · rw [abs_of_nonneg l] at u
      constructor <;> intro _ <;> linarith
    · rw [abs_of_nonpos l] at u
      constructor <;> intro _ <;> linarith
  simp only [tag,← b,q]

theorem color_of_map (g : Rn N → Fin n → ℝ) (a : ∀ x ≠ 0, g x ≠ 0)
    (b : ∀ x ≠ 0, g (-x) = -g x) (s : ∀ x ≠ 0, ContinuousAt g x) :
    Coloring (fun x => tag (g x)) := by
  refine ⟨fun x hx => by rw [b x hx,tag_neg (a x hx)],?_⟩
  intro D hd h0
  have p : ∀ x ∈ D, x ≠ 0 := fun x hx e => h0 (e ▸ hx)
  have c : ContinuousOn g D := fun x hx => (s x (p x hx)).continuousWithinAt
  rcases D.eq_empty_or_nonempty with e|e
  · refine ⟨1,one_pos,?_⟩
    intro l hl _
    have r : l = [] := by
      by_contra h
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ h
      simpa [e] using hl x hx
    simp [r,Coherent]
  obtain ⟨w,hw,m⟩ := hd.exists_isMinOn e c.norm
  obtain ⟨δ,d,t⟩ := Metric.uniformContinuousOn_iff.mp
    (hd.uniformContinuousOn_of_continuous c) _ (norm_pos_iff.mpr (a w (p w hw)))
  refine ⟨δ/2,half_pos d,?_⟩
  intro l v k i hi j hj
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
  exact tag_close ((t x (v x hx) y (v y hy) ((k x hx y hy).trans_lt (half_lt_self d))).trans_le
    (m (v x hx)))

end Sphere
end Chirp
#print axioms Chirp.Sphere.idx_norm
#print axioms Chirp.Sphere.tag_neg
#print axioms Chirp.Sphere.tag_close
#print axioms Chirp.Sphere.color_of_map
