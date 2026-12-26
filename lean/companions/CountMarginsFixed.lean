import CountDensity
import HankelCount
import SharpCutCounts

open Module MeasureTheory Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Counts
open Forecast Rect Expansion Paths
variable {α b L η : ℝ} {k H : ℕ} (P : Plan α k) {g : ℝ → ℝ} {v y : ℝ} {r : Tile}

lemma scale_eq (H j : ℕ) (b : ℝ) : scale (half j) b H = b * eps H ^ j := by
  have h : 0 ≤ (H:ℝ) := by positivity
  rw [scale,half,Real.rpow_neg h,eps,one_div,inv_pow,Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast h,show (1:ℝ)/2*j = (j:ℝ)/2 by ring]

lemma divide_edit {x y : ℝ} (h : 0 < H) (a : x < y + η*H) :
    x / H < y / H + η := by
  have p : 0 < (H:ℝ) := by exact_mod_cast h
  rw [div_lt_iff₀ p,add_mul,div_mul_cancel₀ _ p.ne']
  exact a

theorem normalized_anti (α : ℝ) (H : ℕ) : Antitone (normalized α H) := by
  intro a b hab
  rw [normalized,normalized,number_eq,number_eq]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (Paths.count_mono (hankel H (chirpTap α H)) hab)) (by positivity)

/-- Pass from the moving Section 3 margins to any two fixed comparison
levels. This lets the plan and both Riemann tests stay fixed as H grows. -/
theorem fixed_bounds (good : P.Good η) (hb : 0 < b) {a c : ℝ} (lo : a < b) (hi : b < c) :
    ∀ᶠ H : ℕ in atTop,
      let N := normalized α H (scale (half (k+1)) b H)
      (P.predicted H c:ℝ)/H < N + η ∧ N < (P.predicted H a:ℝ)/H + η := by
  obtain ⟨C,_,s⟩ := P.sharp_cut_counts good hb
  have t : Tendsto (fun H : ℕ => C / H) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [s,t.eventually (gt_mem_nhds (sub_pos.mpr lo)),
    t.eventually (gt_mem_nhds (sub_pos.mpr hi)),eventually_gt_atTop (0:ℕ)] with H f l u h
  dsimp only at f ⊢
  have p := eps_pos h
  rw [sampled_count α (by positivity)] at f
  rw [scale_eq,normalized]
  have r := predicted_anti P H (show b+C/H ≤ c by linarith)
  have z := predicted_anti P H (show a ≤ b-C/H by linarith)
  exact ⟨divide_edit h ((Nat.cast_le.mpr r).trans_lt f.1),
    divide_edit h (f.2.trans_le (add_le_add_left (Nat.cast_le.mpr z) _))⟩

end Counts
end Chirp
#print axioms Chirp.Counts.scale_eq
#print axioms Chirp.Counts.normalized_anti
#print axioms Chirp.Counts.fixed_bounds
