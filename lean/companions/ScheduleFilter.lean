import ScheduleFormula
import CausalFinite

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Schedule

namespace FIR
open Paths Causal

/- This interface separates the general Section 5 implication from
the analysis of a particular scalar filter family. The hypotheses
are the outer bounds of (2) and the first strong-value estimate. -/
def cut (h : ℕ → ℕ → ℂ) (H : ℕ) (t : ℝ) := (cutCount H (h H) t : ℝ) / H
def memory (h : ℕ → ℕ → ℂ) (H : ℕ) (t : ℝ) := (Dilation.general 1 H (h H) t : ℝ) / H
def linear (h : ℕ → ℕ → ℂ) (H : ℕ) (t : ℝ) := (Dilation.stat 1 H (h H) t : ℝ) / H

structure FixedLevels (h : ℕ → ℕ → ℂ) (q : ℝ → ℝ) (W : ℕ → ℝ → ℝ)
    (e : ℕ → ℝ) (B : ℝ) : Prop where
  base : level q 0 ≤ liminf (fun H => cut h H B) atTop
  lower : ∀ k : ℕ, ∀ b : ℝ, 0 < b →
    strict q W k b ≤ liminf (fun H => cut h H (b*e H^(k+1))) atTop
  upper : ∀ k : ℕ, ∀ b : ℝ, 0 < b →
    limsup (fun H => linear h H (b*e H^(k+1))) atTop ≤ weak q W k b

variable {h : ℕ → ℕ → ℂ} {q : ℝ → ℝ} {W : ℕ → ℝ → ℝ}
  {e t : ℕ → ℝ} {B : ℝ}

lemma cap (h : ℕ → ℕ → ℂ) (H : ℕ) (z : ℝ) : linear h H z ≤ 1 := by
  rcases H.eq_zero_or_pos with a|a
  · simp [linear,a]
  apply (div_le_one (by positivity : (0:ℝ) < H)).mpr
  exact_mod_cast (show Dilation.stat 1 H (h H) z ≤ H by
    simpa only [one_mul] using (Dilation.upper 1 H (h H) z).2)

lemma sandwich {H : ℕ} {z : ℝ} (pad : ∀ i, H < i → h H i = 0) (hz : 0 ≤ z) :
    cut h H z ≤ memory h H z ∧ memory h H z ≤ linear h H z := by
  have r := nonlinear_lower Sphere.real_antipodes pad hz
  exact ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr r) (Nat.cast_nonneg H),
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Dilation.upper _ _ _ _).1) (Nat.cast_nonneg H)⟩

theorem FixedLevels.estimates (f : FixedLevels h q W e B) :
    Lower (level q 0) B (strict q W) e (cut h) ∧ Upper (weak q W) e (linear h) := by
  have nn (w : ℕ → ℝ) : IsBoundedUnder (· ≥ ·) atTop (fun H => cut h H (w H)) :=
    isBoundedUnder_of_eventually_ge (a := 0)
      (Eventually.of_forall fun _ => by unfold cut; positivity)
  refine ⟨⟨?_,fun _ hx => eventually_lt_of_lt_liminf (hx.trans_le f.base) (nn _),?_⟩,
    ⟨?_,Eventually.of_forall fun H z _ => cap h H z,?_⟩⟩
  · intro H x _ y _ r
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (count_mono (Counts.hankel H (h H)) r)) (Nat.cast_nonneg H)
  · intro k b hb x hx
    exact eventually_lt_of_lt_liminf (hx.trans_le (f.lower k b hb)) (nn _)
  · intro H x hx y hy r
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (stat_anti H (h H) hx hy r)) (Nat.cast_nonneg H)
  intro k b hb y hy
  exact eventually_lt_of_limsup_lt ((f.upper k b hb).trans_lt hy)
    (isBoundedUnder_of_eventually_le (Eventually.of_forall fun H => cap h H _))

/-- For any scalar FIR family, pass from the fixed estimates to (6) for
all three fractions. The family can include arbitrary direct terms. -/
theorem equation_six (pad : ∀ H i, H < i → h H i = 0) (a : Layers q W) (nt : NoTies q W)
    (s : Shrinks e) (hB : 0 < B) (f : FixedLevels h q W e B)
    (nn : ∀ᶠ H in atTop, 0 ≤ t H) (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun H => cut h H (t H) - series q W (e H) (t H)) atTop (𝓝 0) ∧
    Tendsto (fun H => memory h H (t H) - series q W (e H) (t H)) atTop (𝓝 0) ∧
    Tendsto (fun H => linear h H (t H) - series q W (e H) (t H)) atTop (𝓝 0) := by
  obtain ⟨l,u⟩ := f.estimates
  have bounds := nn.mono fun H z => sandwich (pad H) z
  exact ⟨a.equation_six nt s hB l u nn ht (bounds.mono fun _ b => ⟨le_rfl,b.1.trans b.2⟩),
    a.equation_six nt s hB l u nn ht bounds,
    a.equation_six nt s hB l u nn ht (bounds.mono fun _ b => ⟨b.1.trans b.2,le_rfl⟩)⟩

end FIR

end Schedule
end Chirp
#print axioms Chirp.Schedule.FIR.cap
#print axioms Chirp.Schedule.FIR.FixedLevels.estimates
#print axioms Chirp.Schedule.FIR.equation_six
