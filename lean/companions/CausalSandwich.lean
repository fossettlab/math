import SectionFourUpper
import CausalLower

open Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Causal
open Expansion Paths Counts
open Correction Dilation
variable {α b : ℝ} (d : ℕ → ℂ)

def target (α : ℝ) (d : ℕ → ℂ) (H : ℕ) := withDirect (d H) (chirpTap α H)

def linearFraction (α : ℝ) (d : ℕ → ℂ) (H : ℕ) (t : ℝ) : ℝ :=
  stat 1 H (target α d H) t / (H:ℝ)

def generalFraction (α : ℝ) (d : ℕ → ℂ) (H : ℕ) (t : ℝ) : ℝ :=
  general 1 H (target α d H) t / (H:ℝ)

lemma target_pad (α : ℝ) (H : ℕ) : ∀ i, H < i → target α d H i = 0 := by
  intro i h
  simp [target,withDirect,chirpTap,show i ≠ 0 by omega,not_le.mpr h]

theorem linear_between : Between (normalized α) (linearFraction α d) (linearFraction α d) := by
  intro H _ t h
  have u := linear_lower (target_pad d α H) h.le
  unfold target at u
  rw [direct_hankel,← number_eq] at u
  exact ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr u) (by positivity),le_rfl⟩

theorem general_between (bu : Forecast.RealAntipodes) :
    Between (normalized α) (generalFraction α d) (linearFraction α d) := by
  intro H _ t h
  have u := nonlinear_lower bu (target_pad d α H) h.le
  unfold target at u
  rw [direct_hankel,← number_eq] at u
  exact ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr u) (by positivity),
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Dilation.upper _ _ _ _).1) (by positivity)⟩

theorem processor_bracket (ha : 0 < α) (ht : α < 1) :
    Bracket α (normalized α) (linearFraction α d) := by
  intro k b hb
  refine ⟨(count_bracket ha ht k b hb).1,?_⟩
  rw [collapse α k hb]
  intro x hx
  filter_upwards [section_four_upper ha ht k hb hx] with H e
  obtain ⟨m,r,f⟩ := e (d H)
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr f.bound.2)
    (Nat.cast_nonneg H)).trans_lt r

lemma linear_anti (H : ℕ) : AntitoneOn (linearFraction α d H) (Ioi 0) :=
  fun _ ha _ hb e => div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (stat_anti _ _ ha hb e)) (Nat.cast_nonneg H)

lemma general_anti (H : ℕ) : AntitoneOn (generalFraction α d H) (Ioi 0) := by
  intro a ha b _ e
  let w := target α d H
  have s : Feasible 1 H (general 1 H w a) w a :=
    Nat.find_spec (show ∃ n, Feasible 1 H n w a from ⟨_,inclusion (fits_delay _ _ _ _)⟩)
  obtain ⟨F,z,O,c,g⟩ := s
  have l : general 1 H w b ≤ general 1 H w a :=
    Nat.find_min' _ (show Feasible 1 H (general 1 H w a) w b from
      ⟨F,z,O,c,accurate_mono (le_of_lt ha) e g⟩)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr l) (Nat.cast_nonneg H)

end Causal
end Chirp
#print axioms Chirp.Causal.linear_between
#print axioms Chirp.Causal.general_between
#print axioms Chirp.Causal.processor_bracket
#print axioms Chirp.Causal.linear_anti
#print axioms Chirp.Causal.general_anti
