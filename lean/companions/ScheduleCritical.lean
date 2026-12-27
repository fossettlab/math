import ScheduleSeries

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Schedule

def Shrinks (e : ℕ → ℝ) := Tendsto e atTop (𝓝[>] 0)

variable {P : ℕ → ℝ} {F : ℕ → ℝ → ℝ} {e : ℕ → ℝ} {b : ℝ} {k i : ℕ}

lemma Shrinks.pos (s : Shrinks e) : ∀ᶠ H in atTop, 0 < e H :=
  tendsto_nhdsWithin_iff.mp s |>.2

lemma Shrinks.vanish (s : Shrinks e) : Tendsto e atTop (𝓝 0) :=
  (tendsto_nhdsWithin_iff.mp s).1

lemma Shrinks.power (s : Shrinks e) {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun H => e H ^ n) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,s.pos.mono fun _ h => pow_pos h n⟩
  simpa only [zero_pow hn] using s.vanish.pow n

/-- The ratios in layers below a fixed transition tend to zero. -/
theorem Shrinks.earlier (s : Shrinks e) (hb : 0 < b) (hi : i < k) :
    Tendsto (fun H => b * e H^(k+1) / e H^(i+1)) atTop (𝓝[>] 0) := by
  have a := (s.power (show k+1-(i+1) ≠ 0 by omega))
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have t := (tendsto_nhdsWithin_iff.mp a).1.const_mul b
    rw [mul_zero] at t
    apply t.congr'
    filter_upwards [s.pos] with H h
    rw [pow_sub₀ _ h.ne' (by omega),div_eq_mul_inv,mul_assoc]
  filter_upwards [s.pos] with H h
  exact div_pos (mul_pos hb (pow_pos h _)) (pow_pos h _)

/-- The ratios in later layers escape to infinity. -/
theorem Shrinks.later (s : Shrinks e) (hb : 0 < b) (hi : k < i) :
    Tendsto (fun H => b * e H^(k+1) / e H^(i+1)) atTop atTop := by
  have t := (s.earlier (inv_pos.mpr hb) hi).inv_tendsto_nhdsGT_zero
  apply t.congr'
  filter_upwards [s.pos] with H h
  simp only [Pi.inv_apply,inv_div]
  field_simp

/-- The limiting contribution is full below k, partial at k, and zero above. -/
def contribution (P : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (k : ℕ) (b : ℝ) (i : ℕ) :=
  if i < k then mass P i else if i = k then F k b - P k else 0

lemma contribution_sum (P : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (k : ℕ) (b : ℝ) :
    P 0 + ∑' i, contribution P F k b i = F k b := by
  rw [tsum_eq_sum (s := Finset.range (k+1)) (fun i h => by
    rw [Finset.mem_range] at h
    rw [contribution,if_neg (by omega),if_neg (by omega)]),Finset.sum_range_succ]
  have r : (∑ i ∈ Finset.range k, contribution P F k b i) = P k - P 0 := by
    rw [← Finset.sum_range_sub P]
    exact Finset.sum_congr rfl fun i h => by
      rw [contribution,if_pos (Finset.mem_range.mp h),mass]
  rw [r,contribution,if_neg (lt_irrefl _),if_pos rfl]
  ring

namespace Profile
variable (p : Profile P F)
include p

theorem term_limit (s : Shrinks e) (hb : 0 < b) (k i : ℕ) :
    Tendsto (fun H => term P F (e H) (b * e H^(k+1)) i)
      atTop (𝓝 (contribution P F k b i)) := by
  unfold term contribution
  split
  · rename_i h
    exact ((p.small i).comp (s.earlier hb h)).sub_const _
  rename_i h
  split
  · rename_i u
    subst i
    apply tendsto_const_nhds.congr'
    filter_upwards [s.pos] with H h
    rw [mul_div_cancel_right₀ _ (pow_ne_zero _ h.ne')]
  rename_i u
  have r := ((p.large i).comp (s.later hb (lt_of_le_of_ne (not_lt.mp h) (Ne.symm u)))).sub_const (P i)
  rw [sub_self] at r
  exact r

/-- Agreement of the infinite series with each fixed critical experiment.
The mass bound is summable independently of H and of the tolerance. -/
theorem critical (s : Shrinks e) (k : ℕ) (hb : 0 < b) :
    Tendsto (fun H => prediction P F (e H) (b * e H^(k+1))) atTop (𝓝 (F k b)) := by
  have a := tendsto_tsum_of_dominated_convergence
    (f := fun H => term P F (e H) (b * e H^(k+1)))
    p.mass_sum.summable (p.term_limit s hb k) (by
      filter_upwards [s.pos] with H h i
      have g := p.term_bounds h.le (mul_pos hb (pow_pos h (k+1))).le i
      rw [Real.norm_eq_abs,abs_of_nonneg g.1]
      exact g.2)
  have d := a.const_add (P 0)
  rw [contribution_sum] at d
  exact d

end Profile

end Schedule
end Chirp
#print axioms Chirp.Schedule.Shrinks.earlier
#print axioms Chirp.Schedule.Shrinks.later
#print axioms Chirp.Schedule.contribution_sum
#print axioms Chirp.Schedule.Profile.term_limit
#print axioms Chirp.Schedule.Profile.critical
