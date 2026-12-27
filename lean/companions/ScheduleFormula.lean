import ScheduleTies
import ScheduleUniform

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Schedule

variable {q : ℝ → ℝ} {W : ℕ → ℝ → ℝ} {L U : ℕ → ℝ → ℝ}
  {e t y : ℕ → ℝ} {B δ : ℝ}

lemma vanishing_window (hB : 0 < B) (nn : ∀ᶠ H in atTop, 0 ≤ t H)
    (ht : Tendsto t atTop (𝓝 0)) : ∀ᶠ H in atTop, t H ∈ Icc 0 B := by
  filter_upwards [nn,ht.eventually (gt_mem_nhds hB)] with H l u
  exact ⟨l,u.le⟩

namespace Layers
variable (a : Layers q W)
include a

/-- Uniform control of the omitted integrals in (6), even at ties. -/
theorem tail_bound {r z : ℝ} (hr : 0 < r) (hz : 0 ≤ z) (J : ℕ) :
    Summable (retained q W r z) ∧
    series q W r z - (level q 0 + ∑ k ∈ Finset.range J, retained q W r z k)
      ∈ Icc (0:ℝ) (1-level q J) := by
  rw [series_eq _ _ hr,retained_eq _ _ hr]
  exact ⟨a.profile.summable hr.le hz,a.profile.truncation hr.le hz J⟩

theorem exact_series {r : ℝ} (hr : 0 < r) :
    series q W r 0 = 1 := by
  rw [series_eq _ _ hr,a.profile.prediction_zero]

/-- With no positive tie mass the upper comparisons with the weak
test can be used as upper comparisons with the strict test. -/
lemma upper_strict (nt : NoTies q W) (u : Upper (weak q W) e U) :
    Upper (strict q W) e U := by
  refine ⟨u.anti,u.cap,?_⟩
  intro k b hb y hy
  exact u.critical k b hb y ((a.coincide nt k hb).trans_lt hy)

/-- The whole interval of fractions between the lower and upper
estimates is uniformly approximated by the sum in (6). -/
theorem uniform (nt : NoTies q W) (s : Shrinks e) (hB : 0 ≤ B)
    (l : Lower (level q 0) B (strict q W) e L) (u : Upper (weak q W) e U)
    (hd : 0 < δ) :
    ∀ᶠ H in atTop, ∀ z ∈ Icc 0 B, ∀ w ∈ Icc (L H z) (U H z),
      |w - series q W (e H) z| < δ := by
  filter_upwards [s.pos,a.profile.uniform (a.continuousCurves nt) s hB l (a.upper_strict nt u) hd]
    with H he b z hz w hw
  rw [series_eq _ _ he]
  exact b z hz w hw

/-- Equation (6) as a consequence of the fixed-level estimates.
No convergence of any individual rescaled tolerance is required. -/
theorem equation_six (nt : NoTies q W) (s : Shrinks e) (hB : 0 < B)
    (l : Lower (level q 0) B (strict q W) e L) (u : Upper (weak q W) e U)
    (nn : ∀ᶠ H in atTop, 0 ≤ t H) (ht : Tendsto t atTop (𝓝 0))
    (hy : ∀ᶠ H in atTop, y H ∈ Icc (L H (t H)) (U H (t H))) :
    Tendsto (fun H => y H - series q W (e H) (t H)) atTop (𝓝 0) := by
  apply (a.profile.track (a.continuousCurves nt) s hB.le l (a.upper_strict nt u) (vanishing_window hB nn ht) hy).congr'
  filter_upwards [s.pos] with H h
  rw [series_eq _ _ h]

end Layers

end Schedule
end Chirp
#print axioms Chirp.Schedule.Layers.tail_bound
#print axioms Chirp.Schedule.Layers.exact_series
#print axioms Chirp.Schedule.Layers.uniform
#print axioms Chirp.Schedule.Layers.equation_six
