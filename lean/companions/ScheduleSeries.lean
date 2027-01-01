import Transition
import Mathlib.Analysis.Normed.Group.Tannery

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Schedule

/-- The critical curve at index k is the paper's F_{k+1}.
The zero threshold retains all of its layer. -/
structure Profile (P : ℕ → ℝ) (F : ℕ → ℝ → ℝ) : Prop where
  limit : Tendsto P atTop (𝓝 1)
  decreasing : ∀ k, Antitone (F k)
  zero : ∀ k, F k 0 = P (k+1)
  small : ∀ k, Tendsto (F k) (𝓝[>] 0) (𝓝 (P (k+1)))
  large : ∀ k, Tendsto (F k) atTop (𝓝 (P k))

/-- Needed for the comparison at arbitrary tolerances, but neither
for summability nor for the evaluation at fixed critical levels. -/
def ContinuousCurves (F : ℕ → ℝ → ℝ) := ∀ k, ContinuousOn (F k) (Ioi 0)

def mass (P : ℕ → ℝ) (k : ℕ) := P (k+1) - P k

def term (P : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (e t : ℝ) (k : ℕ) :=
  F k (t / e^(k+1)) - P k

/-- The prediction in (6), before replacing increments of the
critical curves by integrals. The scale e is positive at positive H. -/
def prediction (P : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (e t : ℝ) :=
  P 0 + ∑' k, term P F e t k

namespace Profile

variable {P : ℕ → ℝ} {F : ℕ → ℝ → ℝ} (p : Profile P F) {e t : ℝ}

include p

lemma mass_nonneg (k : ℕ) : 0 ≤ mass P k := by
  rw [mass,← p.zero k]
  exact sub_nonneg.mpr ((p.decreasing k).le_of_tendsto (p.large k) 0)

theorem mass_sum : HasSum (mass P) (1-P 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg p.mass_nonneg]
  simp only [mass,Finset.sum_range_sub]
  exact p.limit.sub_const (P 0)

theorem term_bounds (he : 0 ≤ e) (ht : 0 ≤ t) (k : ℕ) :
    term P F e t k ∈ Icc (0:ℝ) (mass P k) := by
  rw [term,mass,← p.zero k]
  exact ⟨sub_nonneg.mpr ((p.decreasing k).le_of_tendsto (p.large k) _),
    sub_le_sub ((p.decreasing k) (by positivity)) le_rfl⟩

theorem summable (he : 0 ≤ e) (ht : 0 ≤ t) : Summable (term P F e t) :=
  .of_nonneg_of_le (fun k => (p.term_bounds he ht k).1)
    (fun k => (p.term_bounds he ht k).2) p.mass_sum.summable

theorem truncation (he : 0 ≤ e) (ht : 0 ≤ t) (J : ℕ) :
    prediction P F e t - (P 0 + ∑ k ∈ Finset.range J, term P F e t k)
      ∈ Icc (0:ℝ) (1-P J) := by
  have h := p.summable he ht
  have b := p.mass_sum.summable
  rw [prediction,add_sub_add_left_eq_sub,← h.sum_add_tsum_nat_add J,add_sub_cancel_left]
  refine ⟨tsum_nonneg fun k => (p.term_bounds he ht _).1,?_⟩
  have c := b.sum_add_tsum_nat_add J
  rw [p.mass_sum.tsum_eq] at c
  have r : (∑ i ∈ Finset.range J, mass P i) = P J - P 0 :=
    Finset.sum_range_sub P J
  rw [r] at c
  have a := (summable_nat_add_iff J).mpr h
  have d := (summable_nat_add_iff J).mpr b
  refine (a.tsum_le_tsum (fun k => (p.term_bounds he ht _).2) d).trans ?_
  exact le_of_eq (by linarith)

theorem bounds (he : 0 ≤ e) (ht : 0 ≤ t) :
    prediction P F e t ∈ Icc (P 0) 1 := by
  have h := p.truncation he ht 0
  simp only [Finset.range_zero,Finset.sum_empty,add_zero,mem_Icc] at h
  exact ⟨by linarith,by linarith⟩

theorem prediction_zero (e : ℝ) : prediction P F e 0 = 1 := by
  have h : term P F e 0 = mass P := by
    funext k
    rw [term,zero_div,p.zero,mass]
  rw [prediction,h,p.mass_sum.tsum_eq]
  ring

theorem prediction_anti (he : 0 ≤ e) :
    AntitoneOn (prediction P F e) (Ici 0) := by
  intro x hx y hy h
  refine add_le_add le_rfl ((p.summable he hy).tsum_le_tsum (fun k => ?_) (p.summable he hx))
  exact sub_le_sub ((p.decreasing k) (div_le_div_of_nonneg_right h (pow_nonneg he _))) le_rfl

end Profile

end Schedule
end Chirp
#print axioms Chirp.Schedule.Profile.mass_sum
#print axioms Chirp.Schedule.Profile.term_bounds
#print axioms Chirp.Schedule.Profile.summable
#print axioms Chirp.Schedule.Profile.truncation
#print axioms Chirp.Schedule.Profile.bounds
#print axioms Chirp.Schedule.Profile.prediction_zero
#print axioms Chirp.Schedule.Profile.prediction_anti
