import ScheduleProcessors
import SchedulePlateaus

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Schedule

open Paths Counts Causal

variable {α B δ : ℝ} {t : ℕ → ℝ}

/-- At each sufficiently large horizon, one bound works for all
tolerances in [0,B] and all direct coefficients simultaneously. -/
theorem uniform_quadratic (ha : 0 < α) (ht : α < 1) (hb : 0 ≤ B)
    (hu : B < 1 / Real.sqrt α) (hd : 0 < δ) :
    ∀ᶠ H in atTop, ∀ z ∈ Icc 0 B, ∀ d : ℕ → ℂ,
      |normalized α H z - formula α H z| < δ ∧
      |generalFraction α d H z - formula α H z| < δ ∧
      |linearFraction α d H z - formula α H z| < δ := by
  have h := (quadratic_layers ha).uniform (quadratic_no_ties ha) eps_shrinks hb
    (lower_estimates ha ht hb hu) (upper_estimates ha ht) hd
  filter_upwards [h] with H a z hz d
  obtain ⟨r,s,u⟩ := sandwich α d H hz.1
  exact ⟨a _ hz _ ⟨le_rfl,r.trans (s.trans u)⟩,a _ hz _ ⟨r,s.trans u⟩,a _ hz _ ⟨r.trans s,u⟩⟩

lemma all_three (α : ℝ) (d : ℕ → ℂ) (nn : ∀ᶠ H in atTop, 0 ≤ t H)
    (R : (ℕ → ℝ) → Prop)
    (h : ∀ y, (∀ᶠ H in atTop, y H ∈ Icc (normalized α H (t H)) (linearSup α H (t H))) → R y) :
    R (fun H => normalized α H (t H)) ∧
    R (fun H => generalFraction α d H (t H)) ∧ R (fun H => linearFraction α d H (t H)) := by
  have l := nn.mono fun H ht => sandwich α d H ht
  exact ⟨h _ (l.mono fun _ a => ⟨le_rfl,a.1.trans (a.2.1.trans a.2.2)⟩),
    h _ (l.mono fun _ a => ⟨a.1,a.2.1.trans a.2.2⟩),
    h _ (l.mono fun _ a => ⟨a.1.trans a.2.1,a.2.2⟩)⟩

/-- Equation (6) for the original quadratic chirp. Only the differences
tend to zero in general. The tolerances may oscillate or equal zero. -/
theorem equation_six (ha : 0 < α) (ht : α < 1)
    (nn : ∀ᶠ H in atTop, 0 ≤ t H) (vanish : Tendsto t atTop (𝓝 0)) (d : ℕ → ℂ) :
    Tendsto (fun H => normalized α H (t H) - formula α H (t H)) atTop (𝓝 0) ∧
    Tendsto (fun H => generalFraction α d H (t H) - formula α H (t H)) atTop (𝓝 0) ∧
    Tendsto (fun H => linearFraction α d H (t H) - formula α H (t H)) atTop (𝓝 0) := by
  have r : 0 < 1 / Real.sqrt α := by positivity
  apply all_three α d nn (fun y => Tendsto (fun H => y H - formula α H (t H)) atTop (𝓝 0))
  intro y h
  exact (quadratic_layers ha).equation_six (quadratic_no_ties ha) eps_shrinks (half_pos r)
    (lower_estimates ha ht (half_pos r).le (half_lt_self r)) (upper_estimates ha ht) nn vanish h

/-- Section 5 between successive scales, including the first gap. -/
theorem between (ha : 0 < α) (ht : α < 1) (j : ℕ)
    (hp : ∀ᶠ H in atTop, 0 < t H)
    (lo : Tendsto (fun H => t H / eps H^j) atTop (𝓝 0))
    (hi : Tendsto (fun H => eps H^(j+1) / t H) atTop (𝓝 0)) (d : ℕ → ℂ) :
    Tendsto (fun H => normalized α H (t H)) atTop (𝓝 (plateau α j)) ∧
    Tendsto (fun H => generalFraction α d H (t H)) atTop (𝓝 (plateau α j)) ∧
    Tendsto (fun H => linearFraction α d H (t H)) atTop (𝓝 (plateau α j)) := by
  have r : 0 < 1 / Real.sqrt α := by positivity
  apply all_three α d (hp.mono fun _ h => h.le) (fun y => Tendsto y atTop (𝓝 (plateau α j)))
  intro y h
  exact (quadratic_layers ha).between eps_shrinks (half_pos r)
    (lower_estimates ha ht (half_pos r).le (half_lt_self r)) (upper_estimates ha ht) j hp lo hi h

/-- Below every fixed power the full delay-line fraction is necessary. -/
theorem rapid (ha : 0 < α) (ht : α < 1)
    (nn : ∀ᶠ H in atTop, 0 ≤ t H)
    (small : ∀ k : ℕ, 0 < k → Tendsto (fun H => t H / eps H^k) atTop (𝓝 0)) (d : ℕ → ℂ) :
    Tendsto (fun H => normalized α H (t H)) atTop (𝓝 1) ∧
    Tendsto (fun H => generalFraction α d H (t H)) atTop (𝓝 1) ∧
    Tendsto (fun H => linearFraction α d H (t H)) atTop (𝓝 1) := by
  apply all_three α d nn (fun y => Tendsto y atTop (𝓝 1))
  intro y h
  exact (quadratic_layers ha).rapid eps_shrinks (lower_estimates ha ht le_rfl (by positivity))
    (upper_estimates ha ht) nn small h

def truncated (α : ℝ) (H : ℕ) (z : ℝ) (J : ℕ) :=
  α/2 + ∑ k ∈ Finset.range J, retained (delay α) (weight α) (eps H) z k

/-- The tolerance and truncation index may both vary with H. Given
an accuracy, one fixed number of layers suffices for all large H. -/
theorem uniform_truncated (ha : 0 < α) (ht : α < 1) (hb : 0 ≤ B)
    (hu : B < 1 / Real.sqrt α) (hd : 0 < δ) :
    ∃ N : ℕ, ∀ H ≥ N, ∀ J ≥ N, ∀ z ∈ Icc 0 B, ∀ d : ℕ → ℂ,
      |normalized α H z - truncated α H z J| < δ ∧
      |generalFraction α d H z - truncated α H z J| < δ ∧
      |linearFraction α d H z - truncated α H z J| < δ := by
  have a := quadratic_layers ha
  have r := half_pos hd
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and
    (uniform_quadratic ha ht hb hu r))
  obtain ⟨n,hn⟩ := eventually_atTop.1 (a.limit.eventually
    (lt_mem_nhds (show 1-δ/2 < 1 by linarith)))
  refine ⟨max m n,?_⟩
  intro H h J j z hz d
  obtain ⟨hp,f⟩ := hm H ((le_max_left _ _).trans h)
  have b := (a.tail_bound (eps_pos hp) hz.1 J).2
  rw [level_eq,plateau_value ha ht 0,if_pos rfl] at b
  have u := hn J ((le_max_right _ _).trans j)
  have tail : |formula α H z - truncated α H z J| < δ/2 := by
    change 1 - δ/2 < plateau α J at u
    rw [formula,truncated,abs_of_nonneg b.1]
    exact b.2.trans_lt (by linarith)
  have step (x : ℝ) (l : |x - formula α H z| < δ/2) : |x - truncated α H z J| < δ :=
    (abs_sub_le _ (formula α H z) _).trans_lt (by linarith)
  obtain ⟨c,g,l⟩ := f z hz d
  exact ⟨step _ c,step _ g,step _ l⟩

end Schedule
end Chirp
#print axioms Chirp.Schedule.uniform_quadratic
#print axioms Chirp.Schedule.equation_six
#print axioms Chirp.Schedule.uniform_truncated
#print axioms Chirp.Schedule.between
#print axioms Chirp.Schedule.rapid
