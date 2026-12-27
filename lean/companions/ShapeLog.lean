import ShapeScale

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Shape

variable {a b c j x r K : ℝ}

/-- A bound for the secant quotient in the exact scale identity. -/
lemma secant_ratio (hc : 0 < c) (hj : 0 < j) (hk : 0 < K) (hx : |x| ≤ 1)
    (ha : |a-c| ≤ K*(2/j)) (hb : |b-c| ≤ K*(2/j)) (small : 8*K/c ≤ j) :
    |-x*a/b + x| ≤ (8*K/c)/j := by
  have d : K*(2/j) ≤ c/2 := by
    rw [← mul_div_assoc,div_le_iff₀ hj]
    linarith [(div_le_iff₀ hc).mp small]
  have l : c/2 ≤ b := by linarith [(abs_le.mp hb).1]
  have hp : 0 < b := by linarith
  have ab : |b-a| ≤ K*(2/j) + K*(2/j) := by
    rw [abs_sub_comm] at ha
    exact (abs_sub_le b c a).trans (add_le_add hb ha)
  rw [show -x*a/b + x = x*(b-a)/b by field_simp; ring,abs_div,abs_mul,abs_of_pos hp]
  calc
    _ ≤ (K*(2/j) + K*(2/j)) / (c/2) := by
      apply div_le_div₀ (by positivity) _ (by positivity) l
      exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans ab
    _ = _ := by ring

lemma log_remainder (h : |r-1| ≤ 1/2) :
    |Real.log r - (r-1)| ≤ 2 * |r-1|^2 := by
  have p : |1-r| < 1 := by rw [abs_sub_comm]; linarith
  have t := Real.abs_log_sub_add_sum_range_le p 1
  simp only [Finset.range_one,Finset.sum_singleton,zero_add,pow_one,Nat.cast_zero,div_one,
    sub_sub_cancel,show (1:ℕ)+1=2 from rfl] at t
  rw [show 1-r + Real.log r = Real.log r - (r-1) by ring,abs_sub_comm 1 r] at t
  apply t.trans
  rw [div_le_iff₀ (by linarith : 0 < 1 - |r-1|)]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg |r-1|)]

lemma log_linear (hj : 4 ≤ j) (hk : K ≤ j) (hx : |x| ≤ 1)
    (h : |j*(r-1) + x| ≤ K/j) :
    |j * Real.log r + x| ≤ (8+K)/j := by
  have jp : 0 < j := by linarith
  have m : |r-1| ≤ 2/j := by
    rw [le_div_iff₀' jp,← abs_of_pos jp,← abs_mul]
    have w := abs_sub_abs_le_abs_sub (j*(r-1)) (-x)
    rw [sub_neg_eq_add,abs_neg] at w
    linarith [(div_le_one jp).mpr hk]
  have u := log_remainder (m.trans ((div_le_iff₀ jp).mpr (by linarith)))
  rw [show j * Real.log r + x = j * (Real.log r - (r-1)) + (j*(r-1) + x) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos jp,add_div]
  refine add_le_add ?_ h
  calc
    _ ≤ j * (2 * (2/j)^2) := by
      gcongr
      exact u.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) m 2) two_pos.le)
    _ = _ := by field_simp; ring

end Shape
end Chirp
#print axioms Chirp.Shape.secant_ratio
#print axioms Chirp.Shape.log_remainder
#print axioms Chirp.Shape.log_linear
