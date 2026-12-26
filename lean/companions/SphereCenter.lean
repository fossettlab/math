import SphereSubdivision
import Mathlib.Analysis.Convex.Combination

open Set Filter Topology Module
open scoped Classical
noncomputable section
namespace Chirp
namespace Sphere
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {l : List X} {R : ℝ} {N : ℕ} {D : Set X}

def center (l : List X) : X := (l.length:ℝ)⁻¹ • l.sum

lemma center_one (x : X) : center [x] = x := by simp [center]

lemma center_neg (l : List X) : center (l.map Neg.neg) = - center l := by
  have e : (l.map Neg.neg).sum = -l.sum := by
    induction l with
    | nil => simp
    | cons x u ih => simp [ih,add_comm]
  rw [center,center,List.length_map,e,smul_neg]

lemma center_mem (a : Convex ℝ D) (h : l ≠ []) (b : ∀ x ∈ l, x ∈ D) : center l ∈ D := by
  have p : 0 < (l.length:ℝ) := by exact_mod_cast List.length_pos_iff.mpr h
  have t : l.sum = ∑ i, l.get i := by rw [← List.sum_ofFn,List.ofFn_get]
  rw [center,t,Finset.smul_sum]
  apply a.sum_mem
  · intros; exact inv_nonneg.mpr p.le
  · simp [mul_inv_cancel₀ p.ne']
  · intro i _
    exact b (l.get i) (l.get_mem i)

def Small (l : List X) (R : ℝ) := ∀ x ∈ l, ∀ y ∈ l, dist x y ≤ R

lemma sum_dist {x : X} (h : ∀ y ∈ l, dist y x ≤ R) :
    ‖l.sum - (l.length:ℝ) • x‖ ≤ l.length * R := by
  induction l with
  | nil => simp
  | cons y l ih =>
    have a := h y (by simp)
    rw [dist_eq_norm] at a
    rw [List.sum_cons,List.length_cons,Nat.cast_succ,add_smul,one_smul,add_mul,one_mul,
      add_comm y,add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add (ih fun z b => h z (by simp [b])) a)

def ratio (N : ℕ) := 1 - (N:ℝ)⁻¹

lemma ratio_bounds (h : 0 < N) : ratio N ∈ Ico (0:ℝ) 1 := by
  have a : 1 ≤ (N:ℝ) := by exact_mod_cast h
  exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ a),sub_lt_self _ (by positivity)⟩

/-- The contribution of a vertex to its own displacement is zero.
This gives a strict uniform mesh contraction for bounded dimension. -/
theorem center_dist (h : Small l R) (r : 0 ≤ R) (d : l.length ≤ N) {x : X} (m : x ∈ l) :
    dist x (center l) ≤ ratio N * R := by
  obtain ⟨u,e⟩ : ∃ u, l.Perm (x::u) := ⟨_,List.perm_cons_erase m⟩
  have f : ∀ y ∈ u, dist y x ≤ R :=
    fun y a => h y (e.mem_iff.mpr (by simp [a])) x m
  have t : l.length = u.length+1 := e.length_eq
  have a : 0 < (l.length:ℝ) := by rw [t]; positivity
  have b : (l.length:ℝ) ≤ N := by exact_mod_cast d
  have g : center l - x = (l.length:ℝ)⁻¹ • (u.sum - (u.length:ℝ) • x) := by
    have u0 : l.sum - (l.length:ℝ) • x = u.sum - (u.length:ℝ) • x := by
      rw [e.sum_eq,List.sum_cons,t,Nat.cast_succ,add_smul,one_smul]
      abel
    rw [center,← u0,smul_sub,inv_smul_smul₀ a.ne']
  rw [dist_comm,dist_eq_norm,g,norm_smul,Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left (sum_dist f) (by positivity : 0 ≤ (l.length:ℝ)⁻¹)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ r
  have q : (u.length:ℝ) = l.length-1 := by rw [t,Nat.cast_succ]; ring
  rw [q,mul_sub,inv_mul_cancel₀ a.ne',mul_one,ratio]
  exact sub_le_sub_left (by simpa only [one_div] using one_div_le_one_div_of_le a b) _

end Sphere
end Chirp
#print axioms Chirp.Sphere.center_mem
#print axioms Chirp.Sphere.ratio_bounds
#print axioms Chirp.Sphere.center_dist
