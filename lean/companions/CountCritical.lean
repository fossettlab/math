import CountMarginsFixed
import CountContinuity

open Module MeasureTheory Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Counts
open Forecast Rect Expansion Paths

variable {α b : ℝ}

/-- First freeze a one-sided threshold and the area budget, then
let H grow. The bounds before collapsing ties use strict and weak tests. -/
theorem count_bracket (ha : 0 < α) (ht : α < 1) :
    Bracket α (normalized α) (normalized α) := by
  intro k b hb
  obtain ⟨right,left⟩ := curve_sides α k b
  constructor
  · intro x hx
    obtain ⟨c,hc,t⟩ := ((show ∀ᶠ c : ℝ in 𝓝[>] b, b < c from self_mem_nhdsWithin).and
      (right.eventually (lt_mem_nhds hx))).exists
    change x < curve α k c at t
    let η := (curve α k c - x)/3
    obtain ⟨P,good⟩ := plan_exists ha ht k (show 0 < η by unfold η; linarith)
    have m := (mass_close P good (strict_rule α k (hb.trans hc))).2
    have l : x + η < retainedMass P (test α k c) := by unfold η at *; linarith
    filter_upwards [fixed_bounds P good hb hb hc,
      (predicted_limit P (hb.trans hc)).eventually (lt_mem_nhds l)] with H h p
    exact lt_of_add_lt_add_right (p.trans h.1)
  intro x hx
  have pos : ∀ᶠ a : ℝ in 𝓝[<] b, 0 < a := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hb)
  obtain ⟨a,hp,hc,t⟩ := (pos.and ((show ∀ᶠ a : ℝ in 𝓝[<] b, a < b from
    self_mem_nhdsWithin).and (left.eventually (gt_mem_nhds hx)))).exists
  change curve α k a < x at t
  let η := (x - curve α k a)/2
  obtain ⟨P,good⟩ := plan_exists ha ht k (show 0 < η by unfold η; linarith)
  have m := (mass_bounds P (strict_rule α k hp)).1
  have l : retainedMass P (test α k a) < x - η := by unfold η; linarith
  filter_upwards [fixed_bounds P good hb hc (show b < b+1 by linarith),
    (predicted_limit P hp).eventually (gt_mem_nhds l)] with H h p
  exact h.2.trans (lt_sub_iff_add_lt.mp p)

/-- The strict singular-value count of the actual H by H cut at the
j = k+1 transition. No asymptotic hypotheses on the cuts remain. -/
theorem critical_count (ha : 0 < α) (ht : α < 1) (k : ℕ) (hb : 0 < b) :
    Tendsto (fun H => normalized α H (scale (half (k+1)) b H)) atTop (𝓝 (curve α k b)) :=
  critical (count_bracket ha ht) (fun _ _ _ _ => ⟨le_rfl,le_rfl⟩) k hb

end Counts
end Chirp
#print axioms Chirp.Counts.count_bracket
#print axioms Chirp.Counts.critical_count
