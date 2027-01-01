import ScheduleCritical
import ScheduleGrid

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Schedule

/-- The lower estimates used in Section 5. B is a fixed small tolerance
at which the strong singular values already give the first plateau. -/
structure Lower (p B : ℝ) (F : ℕ → ℝ → ℝ) (e : ℕ → ℝ) (L : ℕ → ℝ → ℝ) : Prop where
  anti : ∀ H, AntitoneOn (L H) (Ici 0)
  base : ∀ x < p, ∀ᶠ H in atTop, x < L H B
  critical : ∀ k : ℕ, ∀ b : ℝ, 0 < b → ∀ x < F k b,
    ∀ᶠ H in atTop, x < L H (b*e H^(k+1))

/-- The upper comparison only needs monotonicity at positive tolerances.
At zero the delay line is always available. -/
structure Upper (F : ℕ → ℝ → ℝ) (e : ℕ → ℝ) (U : ℕ → ℝ → ℝ) : Prop where
  anti : ∀ H, AntitoneOn (U H) (Ioi 0)
  cap : ∀ᶠ H in atTop, ∀ t ≥ 0, U H t ≤ 1
  critical : ∀ k : ℕ, ∀ b : ℝ, 0 < b → ∀ y > F k b,
    ∀ᶠ H in atTop, U H (b*e H^(k+1)) < y

variable {P : ℕ → ℝ} {F : ℕ → ℝ → ℝ} {e : ℕ → ℝ}
  {L U : ℕ → ℝ → ℝ} {B δ : ℝ}

theorem Profile.compare (p : Profile P F) (cF : ContinuousCurves F) (s : Shrinks e)
    (l : Lower (P 0) B F e L) (u : Upper F e U) (hd : 0 < δ) :
    ∀ᶠ H in atTop, ∀ t ∈ Icc 0 B, U H t < L H t + δ := by
  apply finite_grid (p := P 0) _ _ _ hd
  · intro x hx
    filter_upwards [l.base x hx] with H a t ht
    exact a.trans_le (l.anti H ht.1 (ht.1.trans ht.2) ht.2)
  · filter_upwards [u.cap] with H a t ht
    exact a t ht.1
  intro x y h r w
  obtain ⟨k,b,hb,a,c⟩ := p.dense_levels cF h r w
  filter_upwards [s.pos,l.critical k b hb x a,u.critical k b hb y c] with H hH hl hu t ht
  have v := mul_pos hb (pow_pos hH (k+1))
  rcases le_total t (b*e H^(k+1)) with i|i
  · exact Or.inr (hl.trans_le (l.anti H ht.1 v.le i))
  exact Or.inl ((u.anti H v (v.trans_le i) i).trans_lt hu)

/-- Both comparisons hold simultaneously for the entire tolerance
window and every value between the two bounds. -/
theorem Profile.uniform (p : Profile P F) (cF : ContinuousCurves F) (s : Shrinks e) (hB : 0 ≤ B)
    (l : Lower (P 0) B F e L) (u : Upper F e U) (hd : 0 < δ) :
    ∀ᶠ H in atTop, ∀ t ∈ Icc 0 B, ∀ y ∈ Icc (L H t) (U H t),
      |y - prediction P F (e H) t| < δ := by
  let g (H : ℕ) := prediction P F (max (e H) 0)
  have c (k : ℕ) (b : ℝ) (hb : 0 < b) :
      Tendsto (fun H => g H (b * e H^(k+1))) atTop (𝓝 (F k b)) := by
    apply (p.critical s k hb).congr'
    filter_upwards [s.pos] with H h
    simp only [g,max_eq_left h.le]
  have a : Lower (P 0) B F e g := by
    refine ⟨fun H => p.prediction_anti (le_max_right _ _),?_,?_⟩
    · intro x hx
      exact Eventually.of_forall fun H => hx.trans_le (p.bounds (le_max_right (e H) _) hB).1
    intro k b hb x hx
    exact (c k b hb).eventually (lt_mem_nhds hx)
  have b : Upper F e g := by
    refine ⟨fun H => (p.prediction_anti (le_max_right (e H) 0)).mono Ioi_subset_Ici_self,?_,?_⟩
    · exact Eventually.of_forall fun H t ht => (p.bounds (le_max_right (e H) _) ht).2
    intro k b hb x hx
    exact (c k b hb).eventually (gt_mem_nhds hx)
  filter_upwards [s.pos,p.compare cF s a u hd,p.compare cF s l b hd] with H h x z t ht y hy
  have r := x t ht
  have v := z t ht
  simp only [g,max_eq_left h.le] at r v
  rw [abs_lt]
  constructor <;> linarith [hy.1,hy.2]

theorem Profile.track (p : Profile P F) (cF : ContinuousCurves F) (s : Shrinks e) (hB : 0 ≤ B)
    (l : Lower (P 0) B F e L) (u : Upper F e U)
    {t y : ℕ → ℝ} (ht : ∀ᶠ H in atTop, t H ∈ Icc 0 B)
    (hy : ∀ᶠ H in atTop, y H ∈ Icc (L H (t H)) (U H (t H))) :
    Tendsto (fun H => y H - prediction P F (e H) (t H)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  filter_upwards [ht,hy,p.uniform cF s hB l u hd] with H a b r
  rw [Real.dist_eq,sub_zero]
  exact r _ a _ b

end Schedule
end Chirp
#print axioms Chirp.Schedule.Profile.compare
#print axioms Chirp.Schedule.Profile.uniform
#print axioms Chirp.Schedule.Profile.track
