import Transition

open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Counts

/-- Approaching a threshold from above retains the strict test. Approaching
from below counts ties before integration. -/
theorem curve_sides (α : ℝ) (k : ℕ) (b : ℝ) :
    Tendsto (curve α k) (𝓝[>] b) (𝓝 (curve α k b)) ∧
    Tendsto (curve α k) (𝓝[<] b) (𝓝 (weakCurve α k b)) := by
  constructor
  · apply curve_limit
    intro v hv
    have h : Tendsto (fun c : ℝ => c * wave k v) (𝓝[>] b) (𝓝 (b * wave k v)) :=
      (show Tendsto (fun x : ℝ => x) (𝓝[>] b) (𝓝 b) from nhdsWithin_le_nhds).mul_const _
    by_cases l : b * wave k v < peak α k
    · filter_upwards [h.eventually (gt_mem_nhds l)] with c hc
      exact (if_pos hc).trans (if_pos l).symm
    filter_upwards [self_mem_nhdsWithin] with c hc
    have a := (not_lt.mp l).trans (mul_le_mul_of_nonneg_right
      (le_of_lt (show b < c from hc)) (wave_pos k hv).le)
    exact (if_neg a.not_gt).trans (if_neg l).symm
  apply curve_limit
  intro v hv
  by_cases l : b * wave k v ≤ peak α k
  · filter_upwards [self_mem_nhdsWithin] with c hc
    have a := (mul_lt_mul_of_pos_right (show c < b from hc) (wave_pos k hv)).trans_le l
    exact (if_pos a).trans (if_pos l).symm
  have h : Tendsto (fun c : ℝ => c * wave k v) (𝓝[<] b) (𝓝 (b * wave k v)) :=
    (show Tendsto (fun x : ℝ => x) (𝓝[<] b) (𝓝 b) from nhdsWithin_le_nhds).mul_const _
  filter_upwards [h.eventually (lt_mem_nhds (not_le.mp l))] with c hc
  exact (if_neg (not_lt.mpr hc.le)).trans (if_neg l).symm

theorem curve_continuous (α : ℝ) (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ContinuousAt (curve α k) b := by
  obtain ⟨r,l⟩ := curve_sides α k b
  rw [collapse α k hb] at l
  exact continuousAt_iff_continuous_left'_right'.mpr ⟨l,r⟩

end Counts
end Chirp
#print axioms Chirp.Counts.curve_sides
#print axioms Chirp.Counts.curve_continuous
