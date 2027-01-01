import Transition

open MeasureTheory Set Filter Topology Module
open scoped ContDiff Classical
noncomputable section
namespace Chirp
namespace Correction
variable {α b δ ν η v l u : ℝ} {k H : ℕ}

def leftEdge (α : ℝ) (k : ℕ) := α / ((k:ℝ)+2)
def rightEdge (α : ℝ) (k : ℕ) := if k = 0 then 1 else α / k

theorem edges (ha : 0 < α) (ht : α < 1) (k : ℕ) :
    0 < leftEdge α k ∧ leftEdge α k < rightEdge α k ∧ rightEdge α k ≤ 1 := by
  have t : α / ((k:ℝ)+2) < α := div_lt_self ha (by linarith [Nat.cast_nonneg (α := ℝ) k])
  unfold leftEdge rightEdge
  refine ⟨by positivity,?_⟩
  split
  · exact ⟨t.trans ht,le_rfl⟩
  rename_i ne
  have p : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ne
  have z : 0 < (k:ℝ) := by linarith
  exact ⟨div_lt_div_of_pos_left ha z (by linarith),(div_le_one z).mpr (ht.le.trans p)⟩

theorem active_edge (ha : 0 < α) (h : k ≠ 0) :
    rightEdge α k ≤ α ∧ k * rightEdge α k = α := by
  have p : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  rw [rightEdge,if_neg h]
  exact ⟨div_le_self ha.le p,mul_div_cancel₀ _ (by linarith : (k:ℝ) ≠ 0)⟩

lemma layer_step {q x : ℝ} (h : 0 < q) :
    0 < min q (max x 0) - min q (max (x-q) 0) ↔ 0 < x ∧ x < 2*q := by
  rw [sub_pos]
  constructor
  · intro t
    constructor
    · by_contra! l
      rw [max_eq_right l,min_eq_right h.le] at t
      exact (le_min h.le (le_max_right _ _)).not_gt t
    by_contra! u
    rw [min_eq_left ((show q ≤ x-q by linarith).trans (le_max_left _ _))] at t
    exact (min_le_left _ _).not_gt t
  rintro ⟨l,u⟩
  rw [max_eq_left l.le]
  exact lt_min ((min_le_right _ _).trans_lt (max_lt (by linarith) h))
    ((min_le_right _ _).trans_lt (max_lt (by linarith) l))

/-- The exact open region where paths of length j = k+1 have positive
mass. At k = 0 it extends all the way through the inactive frequencies. -/
theorem layer_region (ha : 0 < α) (hv : v ∈ Ioo (0:ℝ) 1) (k : ℕ) :
    0 < layer α k v ↔ v ∈ Ioo (leftEdge α k) (rightEdge α k) := by
  let q := min (v/α) 1
  have hp : 0 < q := lt_min (div_pos hv.1 ha) one_pos
  unfold layer Chirp.tail
  rw [Nat.cast_add,Nat.cast_one,show 1-((k:ℝ)+1)*q = 1-k*q-q by ring,
    layer_step hp,mem_Ioo,leftEdge,rightEdge]
  have A : 1 - k*q < 2*q ↔ α / ((k:ℝ)+2) < v := by
    have h : 0 < (k:ℝ)+2 := by positivity
    rw [show 1-k*q < 2*q ↔ 1 / ((k:ℝ)+2) < q by
      rw [div_lt_iff₀ h]; constructor <;> intro z <;> linarith]
    unfold q
    rw [lt_min_iff,div_lt_one h,div_lt_div_iff₀ h ha,div_lt_iff₀ h]
    constructor
    · rintro ⟨l,_⟩; linarith
    intro l; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [A,and_comm]
  apply and_congr_right
  intro _
  split
  · rename_i e
    simp [e,hv.2]
  rename_i ne
  have p : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ne
  have z : 0 < (k:ℝ) := by linarith
  rw [sub_pos,← lt_div_iff₀' z]
  rw [min_lt_iff,or_iff_left (not_lt.mpr ((div_le_one z).mpr p)),
    div_lt_div_iff₀ ha z,one_mul,lt_div_iff₀ z]

end Correction
end Chirp
#print axioms Chirp.Correction.edges
#print axioms Chirp.Correction.active_edge
#print axioms Chirp.Correction.layer_region
