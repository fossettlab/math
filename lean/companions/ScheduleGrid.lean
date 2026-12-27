import ScheduleSeries

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Schedule

variable {P : ℕ → ℝ} {F : ℕ → ℝ → ℝ} {x y : ℝ}

/-- A positive critical coefficient reaches a level in every open gap
above the first plateau and below one. Plateaus may repeat. -/
theorem Profile.dense_levels (p : Profile P F) (cF : ContinuousCurves F)
    (lo : P 0 ≤ x) (hi : x < 1) (lt : x < y) :
    ∃ k : ℕ, ∃ b : ℝ, 0 < b ∧ x < F k b ∧ F k b < y := by
  have ex : ∃ n, x < P n := (p.limit.eventually (lt_mem_nhds hi)).exists
  have n := Nat.find_spec ex
  have nz : Nat.find ex ≠ 0 := fun a => lo.not_gt (a ▸ n)
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero nz
  rw [e] at n
  have m : P k ≤ x := not_lt.mp (Nat.find_min ex (show k < Nat.find ex by rw [e]; omega))
  obtain ⟨z,u,v⟩ := exists_between (lt_min lt n)
  obtain ⟨r,a,c⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((p.large k).eventually (gt_mem_nhds (m.trans_lt u)))).exists
  obtain ⟨w,h,d⟩ := ((show ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b from self_mem_nhdsWithin).and
    ((p.small k).eventually (lt_mem_nhds (v.trans_le (min_le_right _ _))))).exists
  obtain ⟨b,hb,zr⟩ := isPreconnected_Ioi.intermediate_value
    (show r ∈ Ioi (0:ℝ) from a) (show w ∈ Ioi (0:ℝ) from h) (cF k)
    (show z ∈ Icc (F k r) (F k w) from ⟨c.le,d.le⟩)
  exact ⟨k,b,hb,zr.symm ▸ u,zr.symm ▸ v.trans_le (min_le_left _ _)⟩

/-- Discretize the range of the fractions. For each pair x < y, the
comparison rules out f ≥ y and g ≤ x simultaneously. Finitely many
such comparisons suffice for every t in the entire set D. -/
theorem finite_grid {D : Set ℝ} {p : ℝ} {f g : ℕ → ℝ → ℝ}
    (floor : ∀ x < p, ∀ᶠ H in atTop, ∀ t ∈ D, x < g H t)
    (cap : ∀ᶠ H in atTop, ∀ t ∈ D, f H t ≤ 1)
    (compare : ∀ x y, p ≤ x → x < 1 → x < y →
      ∀ᶠ H in atTop, ∀ t ∈ D, f H t < y ∨ x < g H t)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ H in atTop, ∀ t ∈ D, f H t < g H t + δ := by
  let w := δ/2
  have hw : 0 < w := half_pos hd
  have grid (n : ℕ) : ∀ᶠ H in atTop, ∀ t ∈ D,
      f H t < g H t + δ ∨ p + n*w < g H t + w := by
    induction n with
    | zero =>
      filter_upwards [floor (p-w) (by linarith)] with H l t ht
      right
      simpa only [Nat.cast_zero,zero_mul,add_zero] using sub_lt_iff_lt_add.mp (l t ht)
    | succ n ih =>
      let x := p + n*w
      have e : ∀ᶠ H in atTop, ∀ t ∈ D, f H t < x+w ∨ x < g H t := by
        rcases lt_or_ge x 1 with h|h
        · exact compare x (x+w) (le_add_of_nonneg_right (by positivity)) h (by linarith)
        filter_upwards [cap] with H u t ht
        exact Or.inl ((u t ht).trans_lt (by linarith))
      filter_upwards [ih,e] with H a b t ht
      rcases a t ht with done_|r
      · exact Or.inl done_
      change x < g H t + w at r
      rcases b t ht with l|u
      · exact Or.inl (by linarith [show δ = w+w by unfold w; ring])
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact Or.inr (add_lt_add_left u _)
  obtain ⟨n,hn⟩ := exists_nat_gt ((1-p)/w)
  have r := (div_lt_iff₀ hw).mp hn
  filter_upwards [cap,grid n] with H c h t ht
  rcases h t ht with a|a
  · exact a
  linarith [c t ht,show δ = w+w by unfold w; ring]

end Schedule
end Chirp
#print axioms Chirp.Schedule.Profile.dense_levels
#print axioms Chirp.Schedule.finite_grid
