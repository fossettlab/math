import ShapeOperators
import ShapeProcessors
import ShapeHeights
import ShapeRate
import ShapeBias

/-!
# Section 6. The shape of the later transitions

The profile is defined by the one-based complex symbols from Section 2.
`equation_seven` proves the limit by dominated convergence. The separate
`uniform_seven` bound holds for all log displacements at once. Its first
order is attained at the center. For the sampled problem, use
`quadratic_iterated` or the implication `Sweep.iterated` from (2).
-/

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Shape

open Schedule
variable (S : Sweep)

/-- Equation (7) with the paper's strict test. -/
theorem equation_seven (s : ℝ) :
    Tendsto (fun j : ℕ =>
      (S.F j (S.B j * Real.exp s) - level S.delay (j-1)) /
        (level S.delay j - level S.delay (j-1))) atTop
      (𝓝 (∫ x in Ioo (-1:ℝ) 1, if x < -s then 1 - |x| else 0)) :=
  S.paper_limit s

/-- The two tests coincide at every threshold for all sufficiently large
orders, without imposing a no-ties assumption on the sweep. -/
theorem late_agreement :
    ∀ᶠ j : ℕ in atTop, ∀ b : ℝ, S.Fweak j b = S.F j b := by
  filter_upwards [eventually_ge_atTop 1,S.eventual_agreement] with j hj h b
  rw [S.Fweak_eq hj,S.F_eq hj,h b]

/-- A rate for the profiles only. H is absent from both sides. -/
theorem uniform_seven :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ s : ℝ,
      |(S.F j (S.B j * Real.exp s) - level S.delay (j-1)) / S.jump j - triangular s| ≤ C/j ∧
      |(S.Fweak j (S.B j * Real.exp s) - level S.delay (j-1)) / S.jump j - triangular s| ≤ C/j := by
  obtain ⟨C,c,h⟩ := S.uniform_rate
  refine ⟨C,c,?_⟩
  filter_upwards [eventually_ge_atTop 2,h,late_agreement S] with j hj r a s
  rw [a,S.B_eq hj,S.F_eq (by omega)]
  exact ⟨r s,r s⟩

/-- Arbitrary moving or oscillating displacements. This is a difference
limit and does not assert convergence of either curve separately. -/
theorem tracking_seven (t : ℕ → ℝ) :
    Tendsto (fun j : ℕ =>
      (S.F j (S.B j * Real.exp (t j)) - level S.delay (j-1)) / S.jump j -
        triangular (t j)) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := uniform_seven S
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun _ => abs_nonneg _)
  exact h.mono fun j r => (r (t j)).1

/-- Even at a single displacement the general rate is sharp. -/
theorem center_shortfall :
    Tendsto (fun j : ℕ => j * (1/2 -
      (S.F j (S.B j) - level S.delay (j-1)) / S.jump j)) atTop (𝓝 (1/2)) := by
  apply S.center_bias.congr'
  filter_upwards [eventually_ge_atTop 2] with j hj
  rw [Sweep.fraction,Sweep.cutoff,Real.exp_zero,mul_one,S.B_eq hj,S.F_eq (by omega)]

end Shape
end Chirp
#print axioms Chirp.Shape.equation_seven
#print axioms Chirp.Shape.late_agreement
#print axioms Chirp.Shape.uniform_seven
#print axioms Chirp.Shape.tracking_seven
#print axioms Chirp.Shape.center_shortfall
