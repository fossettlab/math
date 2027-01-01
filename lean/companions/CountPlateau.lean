import CountStrong
import CountCritical

open Module MeasureTheory Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Counts
open Forecast Rect Expansion Paths

variable {α b κ : ℝ}

theorem fixed_lower (ha : 0 < α) (ht : α < 1) (hb : 0 ≤ b) (lt : b < 1 / Real.sqrt α)
    {x : ℝ} (hx : x < plateau α 0) : ∀ᶠ H : ℕ in atTop, x < normalized α H b := by
  let η := (plateau α 0 - x)/3
  obtain ⟨P,good⟩ := plan_exists ha ht 0 (show 0 < η by unfold η; linarith)
  have m := (mass_close P good (zero_rule α 0)).2
  have l : x + η < retainedMass P (fun _ => 0) := by unfold η at *; linarith
  filter_upwards [strong_comparison P good hb lt,
    (depth_limit P).eventually (lt_mem_nhds l)] with H h p
  exact lt_of_add_lt_add_right (p.trans h)

/-- Discharge the lower comparison needed below the first critical power. -/
theorem strong_count (ha : 0 < α) (ht : α < 1) : Strong α (normalized α) := by
  intro κ b hk _ x hx
  have p : 0 < 1 / Real.sqrt α := by positivity
  filter_upwards [fixed_lower ha ht (half_pos p).le (half_lt_self p) hx,
    compare_scales (b := b) hk (half_pos p)] with H h u
  simp only [scale,neg_zero,Real.rpow_zero,mul_one] at u
  exact h.trans_le (normalized_anti α H u)

/-- Every open interval between two consecutive transition powers,
including the first interval 0 < κ < 1/2. -/
theorem between_count (ha : 0 < α) (ht : α < 1) (j : ℕ)
    (hb : 0 < b) (lo : half j < κ) (hi : κ < half (j+1)) :
    Tendsto (fun H => normalized α H (scale κ b H)) atTop (𝓝 (plateau α j)) :=
  between_scales ha (count_bracket ha ht) (strong_count ha ht)
    (fun _ _ _ _ => ⟨le_rfl,le_rfl⟩) (fun H => (normalized_anti α H).antitoneOn _)
    j hb lo hi

/-- As a consequence the first plateau also holds for any fixed positive
threshold strictly below the stationary amplitude. -/
theorem fixed_count (ha : 0 < α) (ht : α < 1) (hb : 0 < b) (lt : b < 1 / Real.sqrt α) :
    Tendsto (fun H => normalized α H b) atTop (𝓝 (α/2)) := by
  rw [show α/2 = plateau α 0 by rw [plateau_value ha ht]; simp]
  refine tendsto_order.mpr ⟨fun _ hx => fixed_lower ha ht hb.le lt hx,?_⟩
  intro x hx
  have z := between_count ha ht 0 (b := b) (κ := 1/4) hb
    (by norm_num [half]) (by norm_num [half])
  filter_upwards [z.eventually (gt_mem_nhds hx),
    compare_scales (b := b) (show (0:ℝ) < 1/4 by norm_num) hb] with H h u
  simp only [scale,neg_zero,Real.rpow_zero,mul_one] at u
  exact (normalized_anti α H u).trans_lt h

end Counts
end Chirp
#print axioms Chirp.Counts.fixed_lower
#print axioms Chirp.Counts.strong_count
#print axioms Chirp.Counts.between_count
#print axioms Chirp.Counts.fixed_count
