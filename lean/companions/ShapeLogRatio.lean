import ShapeLog
import ShapeSymbols

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Shape

open Schedule
namespace Sweep
variable (S : Sweep)

/-- A uniform estimate on the full open support. The two secants
of scale are close to the same strictly positive derivative. -/
theorem log_scale :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ x ∈ Ioo (-1:ℝ) 1,
      |(j:ℝ) * Real.log (S.scale (point j 0) / S.scale (point j x)) + x| ≤ C/j := by
  obtain ⟨K,hk,lip⟩ := S.scale_slope
  have c := S.scale_deriv_pos
  have diff (q) (hq : q ∈ Icc (0:ℝ) 1) := (S.scale_smooth hq).differentiableAt one_ne_zero
  refine ⟨8+8*K/deriv S.scale 0,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 4,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8*K/deriv S.scale 0))]
    with j hj h x hx
  have i : 2 ≤ j := by omega
  have p : (0:ℝ) < j := Nat.cast_pos.mpr (by omega)
  have a := (abs_lt.mpr hx).le
  apply log_linear (by exact_mod_cast hj) h a
  rw [scale_identity S.scale_zero i hx (S.scale_pos (point_mem i hx)).ne']
  have u := Ioo_subset_Icc_self (point_mem i hx)
  exact secant_ratio c p hk a
    (bounded_secant diff hk.le lip u (Ioo_subset_Icc_self (point_mem i zero_mem))
      (point_le i hx) (point_le i zero_mem))
    (bounded_secant diff hk.le lip left u (by positivity) (point_le i hx)) h

theorem log_ratio :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ x ∈ Ioo (-1:ℝ) 1,
      |Real.log (S.weight (j-1) (S.chart j x) / S.center j) + x| ≤ C/j := by
  obtain ⟨A,ha,ga⟩ := S.log_gain
  obtain ⟨B,hb,sb⟩ := S.log_scale
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2,sb] with j hj h x hx
  have u := point_mem hj hx
  have v := point_mem hj zero_mem
  have g := div_pos (S.gain_pos (Ioo_subset_Icc_self u)) (S.gain_pos (Ioo_subset_Icc_self v))
  have d := div_pos (S.scale_pos v) (S.scale_pos u)
  rw [S.ratio_eq hj hx,Real.log_mul g.ne' (pow_ne_zero _ d.ne'),Real.log_pow,add_assoc,add_div]
  exact (abs_add_le _ _).trans (add_le_add (ga j hj x hx) (h x hx))

theorem paper_log_ratio :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ x ∈ Ioo (-1:ℝ) 1,
      |Real.log (S.W j (S.p (1 / (j - x))) / S.B j) + x| ≤ C/j := by
  obtain ⟨C,c,r⟩ := S.log_ratio
  refine ⟨C,c,?_⟩
  filter_upwards [r,eventually_ge_atTop 2] with j h hj x hx
  change |Real.log (S.W j (S.p (point j x)) / S.B j) + x| ≤ C/j
  rw [S.B_eq hj,S.W_eq (by omega) (S.inside (point_mem hj hx))]
  exact h x hx

end Sweep

end Shape
end Chirp
#print axioms Chirp.Shape.Sweep.log_scale
#print axioms Chirp.Shape.Sweep.log_ratio
#print axioms Chirp.Shape.Sweep.paper_log_ratio
