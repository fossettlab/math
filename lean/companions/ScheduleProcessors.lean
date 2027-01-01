import ScheduleQuadratic
import ScheduleFilter
import SectionFourRealization

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Schedule

open Paths Counts Causal

variable {α t B : ℝ} {H : ℕ}

/-- One upper bound for all choices of the direct tap, at the same
horizon and tolerance. The supremum is over a bounded nonempty set. -/
def linearSup (α : ℝ) (H : ℕ) (t : ℝ) :=
  ⨆ z : ℂ, linearFraction α (fun _ => z) H t

lemma linear_cap (α : ℝ) (d : ℕ → ℂ) (H : ℕ) (t : ℝ) :
    linearFraction α d H t ≤ 1 :=
  FIR.cap (target α d) H t

theorem below_sup (α : ℝ) (d : ℕ → ℂ) (H : ℕ) (t : ℝ) :
    linearFraction α d H t ≤ linearSup α H t := by
  have b : BddAbove (range (fun z : ℂ => linearFraction α (fun _ => z) H t)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨z,rfl⟩
    exact linear_cap _ _ _ _
  exact le_ciSup b (d H)

/-- The lower comparison includes tolerance zero, where the old
positive-scale interface alone would not suffice. -/
theorem sandwich (α : ℝ) (d : ℕ → ℂ) (H : ℕ) (nn : 0 ≤ t) :
    normalized α H t ≤ generalFraction α d H t ∧
    generalFraction α d H t ≤ linearFraction α d H t ∧
    linearFraction α d H t ≤ linearSup α H t := by
  have h := FIR.sandwich (h := target α d) (target_pad d α H) nn
  unfold FIR.cut cutCount target at h
  rw [Correction.direct_hankel,← number_eq] at h
  exact ⟨h.1,h.2,below_sup _ _ _ _⟩

theorem lower_estimates (ha : 0 < α) (ht : α < 1) (hb : 0 ≤ B) (hu : B < 1 / Real.sqrt α) :
    Lower (level (delay α) 0) B (strict (delay α) (weight α)) eps (normalized α) := by
  refine ⟨fun H => (normalized_anti α H).antitoneOn _,fun _ h => fixed_lower ha ht hb hu h,?_⟩
  intro k b h x hx
  rw [strict_eq ha] at hx
  have c := (critical_count ha ht k h).eventually (lt_mem_nhds hx)
  filter_upwards [c] with H u
  rwa [scale_eq] at u

theorem upper_estimates (ha : 0 < α) (ht : α < 1) :
    Upper (weak (delay α) (weight α)) eps (linearSup α) := by
  constructor
  · intro H x hx y hy l
    apply ciSup_le
    intro z
    exact (linear_anti (fun _ => z) H hx hy l).trans (below_sup α _ _ _)
  · exact Eventually.of_forall fun H t _ => ciSup_le fun _ => linear_cap α _ H t
  intro k b hb y hy
  rw [(quadratic_layers ha).coincide (quadratic_no_ties ha) k hb,strict_eq ha] at hy
  obtain ⟨x,f,r⟩ := exists_between hy
  filter_upwards [section_four_upper ha ht k hb f] with H h
  refine lt_of_le_of_lt (ciSup_le fun z => ?_) r
  obtain ⟨m,a,g⟩ := h z
  rw [scale_eq] at g
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr g.bound.2) (Nat.cast_nonneg H)).trans a.le

end Schedule
end Chirp
#print axioms Chirp.Schedule.linear_cap
#print axioms Chirp.Schedule.below_sup
#print axioms Chirp.Schedule.sandwich
#print axioms Chirp.Schedule.lower_estimates
#print axioms Chirp.Schedule.upper_estimates
