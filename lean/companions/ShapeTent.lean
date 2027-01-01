import ScheduleLayers

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Shape

open Schedule

/-- In Section 6 the physical transition index is j, starting at one.
The coordinate x = j - 1/q fixes the support and the vertex exactly. -/
def point (j : ℕ) (x : ℝ) := 1 / (j - x)

def tent (x : ℝ) := 1 - |x|

def triangular (s : ℝ) := ∫ x in Ioo (-1:ℝ) 1, if x < -s then tent x else 0

variable {j : ℕ} {q : ℝ → ℝ} {x v u : ℝ}

lemma tents (hu : 0 ≤ u) (w : ℝ) :
    min u (max (1-w+u) 0) - min u (max (1-w) 0) = max (u - |w-1|) 0 := by
  rcases le_total w 1 with h|h
  · rw [abs_of_nonpos (by linarith : w-1 ≤ 0),min_eq_left (le_max_of_le_left (by linarith)),
      max_eq_left (by linarith : 0 ≤ 1-w)]
    rcases le_total u (1-w) with l|l
    · rw [min_eq_left l,max_eq_right (by linarith),sub_self]
    rw [min_eq_right l,max_eq_left (by linarith)]
    ring
  rw [abs_of_nonneg (by linarith : 0 ≤ w-1),max_eq_right (by linarith : 1-w ≤ 0),
    min_eq_right hu,sub_zero,min_eq_right (max_le (by linarith) hu)]
  congr 1
  ring

theorem portion_eq (hj : 1 ≤ j) (hv : 0 ≤ q v) :
    portion q (j-1) v = max (q v - |j*q v - 1|) 0 := by
  rw [portion,lengthAt,lengthAt,Nat.sub_add_cancel hj,Nat.cast_sub hj,Nat.cast_one,
    show 1 - ((j:ℝ)-1)*q v = 1 - j*q v + q v by ring]
  exact tents hv _

lemma point_mem (hj : 2 ≤ j) (hx : x ∈ Ioo (-1:ℝ) 1) :
    point j x ∈ Ioo (0:ℝ) 1 := by
  have h : (2:ℝ) ≤ j := by exact_mod_cast hj
  have d : 1 < j-x := by linarith [hx.2]
  exact ⟨one_div_pos.mpr (zero_lt_one.trans d),(one_div_lt_one_div_of_lt zero_lt_one d).trans_eq one_div_one⟩

lemma point_inverse (u : ℝ) (j : ℕ) : point j (j-1/u) = u := by
  rw [point,sub_sub_cancel,one_div_one_div]

lemma point_mul (hj : 2 ≤ j) (hx : x ∈ Ioo (-1:ℝ) 1) :
    j * point j x - 1 = x * point j x := by
  have h : j - x ≠ 0 := (one_div_pos.mp (point_mem hj hx).1).ne'
  unfold point
  field_simp
  ring

lemma tent_pos (hx : x ∈ Ioo (-1:ℝ) 1) : 0 < tent x := sub_pos.mpr (abs_lt.mpr hx)

theorem portion_point (hj : 2 ≤ j) (hx : x ∈ Ioo (-1:ℝ) 1) (h : q v = point j x) :
    portion q (j-1) v = point j x * tent x := by
  have m := (point_mem hj hx).1
  rw [portion_eq (by omega) (by rw [h]; exact m.le),h,point_mul hj hx,abs_mul,abs_of_pos m,
    show point j x - |x| * point j x = point j x * tent x by unfold tent; ring,
    max_eq_left (mul_pos m (tent_pos hx)).le]

theorem supported (hj : 1 ≤ j) (hu : 0 < q v) (h : portion q (j-1) v ≠ 0) :
    (j:ℝ)-1/q v ∈ Ioo (-1:ℝ) 1 := by
  rw [portion_eq hj hu.le] at h
  have a : |j*q v - 1| < q v := by
    by_contra! e
    exact h (max_eq_right (sub_nonpos.mpr e))
  rw [mem_Ioo,← abs_lt,show (j:ℝ)-1/q v = (j*q v - 1)/q v by field_simp,abs_div,
    abs_of_pos hu,div_lt_iff₀ hu,one_mul]
  exact a

end Shape
end Chirp
#print axioms Chirp.Shape.portion_eq
#print axioms Chirp.Shape.point_mem
#print axioms Chirp.Shape.portion_point
#print axioms Chirp.Shape.supported
