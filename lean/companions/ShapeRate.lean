import ShapeComparison
import ShapeLogRatio

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Shape

lemma triangular_bound (s : ℝ) : |triangular s| ≤ 1 := by
  rw [triangular_formula]
  split_ifs <;> rw [abs_le] <;> constructor <;> nlinarith

lemma normalized_error {a b p u v j : ℝ} (hb : 0 < b) (hp : |p| ≤ 1)
    (lb : b/2 ≤ v) (hu : |u-b*p| ≤ a/j) {c : ℝ} (hv : |v-b| ≤ c/j) :
    |u/v - p| ≤ (2*(a+c)/b)/j := by
  have vp : 0 < v := by linarith
  have h : |u - v*p| ≤ (a+c)/j := by
    rw [add_div]
    apply (abs_sub_le _ (b*p) _).trans
    rw [← sub_mul,abs_mul,abs_sub_comm b]
    exact add_le_add hu ((mul_le_of_le_one_right (abs_nonneg _) hp).trans hv)
  rw [div_sub' vp.ne',abs_div,abs_of_pos vp]
  calc
    _ ≤ ((a+c)/j)/(b/2) := div_le_div₀ ((abs_nonneg _).trans h) h (by positivity) lb
    _ = _ := by ring

open Schedule
namespace Sweep
variable (S : Sweep)

lemma threshold_agrees {s d x : ℝ} {j : ℕ} (hj : 2 ≤ j) (hx : x ∈ Ioo (-1:ℝ) 1)
    (h : |Real.log (S.weight (j-1) (S.chart j x) / S.center j) + x| ≤ d)
    (out : x ∉ Icc (-s-d) (-s+d)) :
    S.cutoff j s < S.weight (j-1) (S.chart j x) ↔ x < -s := by
  have p := S.center_pos hj
  have q : 0 < S.weight (j-1) (S.chart j x) := S.weight_pos (point_mem hj hx) _
  rw [cutoff,← lt_div_iff₀' p,← Real.lt_log_iff_exp_lt (div_pos q p)]
  rw [mem_Icc,not_and_or] at out
  rcases abs_le.mp h with ⟨l,r⟩
  constructor <;> intro <;> rcases out with a|a <;> linarith

theorem scaled_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ s : ℝ,
      |(j:ℝ)^3 * (strict S.delay S.weight (j-1) (S.cutoff j s) - level S.delay (j-1)) -
        deriv S.p 0 * triangular s| ≤ C/j := by
  obtain ⟨A,a,m⟩ := S.density_rate
  obtain ⟨B,b,r⟩ := S.log_ratio
  have p := S.rising 0 left
  refine ⟨2*A + 2*B*deriv S.p 0,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2,r] with j hj hr s
  have h := S.compare_tests hj (m j hj)
    (fun v => S.cutoff j s < S.weight (j-1) v) (fun x => x < -s)
    (measurableSet_lt measurable_const (S.layers.mw _)) measurableSet_Iio
    (-s) (d := B/j) (by positivity) (fun x hx => S.threshold_agrees hj hx (hr x hx))
  rw [strict,add_sub_cancel_left,triangular]
  exact h.trans_eq (by ring)

/-- Uniform in the displacement, after taking the fixed-order limits.
Neither the constant nor the first applicable order depends on s. -/
theorem uniform_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ s : ℝ,
      |S.fraction j s - triangular s| ≤ C/j := by
  obtain ⟨A,a,m⟩ := S.scaled_rate
  obtain ⟨B,b,h⟩ := S.scaled_height
  have p := S.rising 0 left
  refine ⟨2*(A+B)/deriv S.p 0,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2,m,
    S.jump_limit.eventually (lt_mem_nhds (half_lt_self p))] with j hj r l s
  have w : (0:ℝ) < j := Nat.cast_pos.mpr (by omega)
  have v := normalized_error p (triangular_bound s) l.le (r s) (h j hj)
  rw [mul_div_mul_left _ _ (pow_ne_zero _ w.ne')] at v
  exact v

end Sweep

end Shape
end Chirp
#print axioms Chirp.Shape.triangular_bound
#print axioms Chirp.Shape.normalized_error
#print axioms Chirp.Shape.Sweep.threshold_agrees
#print axioms Chirp.Shape.Sweep.scaled_rate
#print axioms Chirp.Shape.Sweep.uniform_rate
