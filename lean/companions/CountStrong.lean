import CountMarginsFixed

open Module MeasureTheory Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Counts
open Forecast Rect Expansion Paths

variable {α b η : ℝ} (P : Plan α 0)

/-- All strong singular values on the sampled paths converge uniformly
to the stationary amplitude. A path of depth zero has no such value. -/
theorem strong_cluster {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ i : P.Slot H, ∀ a : ℕ, a < P.depth i.1 →
      |(P.path H (fun _ => 0) i).singularValues a - 1 / Real.sqrt α| < δ := by
  obtain ⟨B,_,p⟩ := P.uniform_point
  obtain ⟨C,_,u⟩ := P.uniform_sharp
  have t : Tendsto (fun H => C*eps H + B*eps H^2) atTop (𝓝 0) := by
    simpa using (eps_limit.const_mul C).add ((eps_limit.pow 2).const_mul B)
  filter_upwards [P.ready,p,u,t.eventually (gt_mem_nhds hδ)] with H h w s m
  intro i a l
  have hv := P.slot_in_tile h i
  have x := w i.1 _ hv
  have f := (s i.1 _ hv).strong a l
  have e := (abs_norm_sub_norm_le _ _).trans x.rates.stationary
  rw [gain_amp (x.active (by omega))] at e
  rw [P.path_is_block]
  exact (abs_sub_le _ _ _).trans_lt ((add_le_add f e).trans_lt m)

/-- Below the stationary amplitude the small operator error in A.4
can be absorbed without weakening the strict threshold. -/
theorem strong_comparison (good : P.Good η) (hb : 0 ≤ b) (lt : b < 1 / Real.sqrt α) :
    ∀ᶠ H : ℕ in atTop,
      (∑ i : P.Slot H, (P.depth i.1:ℝ)) / H < normalized α H b + η := by
  obtain ⟨l,u,R⟩ := zero_band P.parameters.1 P.parameters.2.1 0
  obtain ⟨D,hd,f⟩ := P.cut_counts good R
  let δ := (1 / Real.sqrt α - b)/2
  have dp : 0 < δ := half_pos (sub_pos.mpr lt)
  have t : Tendsto (fun H : ℕ => D/(H:ℝ)^(0+2)) atTop (𝓝 0) := by
    simp only [zero_add,sq]
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop)
  filter_upwards [f,strong_cluster P dp,t.eventually (gt_mem_nhds dp),
    eventually_gt_atTop (0:ℕ)] with H c s a h
  have z := (c b hb).2
  simp only [zero_taps,sampled_count α hb,Plan.pathCount,Nat.cast_sum] at z
  apply divide_edit h
  refine lt_of_le_of_lt (Finset.sum_le_sum ?_) z
  intro i _
  apply Nat.cast_le.mpr
  by_contra! small
  have r := (abs_lt.mp (s i _ small)).1
  let A := P.path H (fun _ => 0) i
  let τ := b + D/(H:ℝ)^(0+2)
  let n := Fintype.card (active A τ)
  apply lt_irrefl n
  apply (gt_iff A (show 0 ≤ τ by unfold τ; positivity)).mp
  change -δ < A.singularValues n - 1 / Real.sqrt α at r
  change τ < A.singularValues n
  unfold τ
  unfold δ at a r
  linarith only [a,r]

end Counts
end Chirp
#print axioms Chirp.Counts.strong_cluster
#print axioms Chirp.Counts.strong_comparison
