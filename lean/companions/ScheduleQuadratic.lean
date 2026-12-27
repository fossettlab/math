import ScheduleFormula
import PathSamples

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Schedule

open Paths

/-- Delay and weight in the quadratic convention. The first layer
includes the inactive interval. Later layers have weight zero there. -/
def delay (α v : ℝ) := min (v/α) 1

def weight (α : ℝ) (k : ℕ) (v : ℝ) :=
  if k = 0 ∨ v < α then W α k v else 0

def formula (α : ℝ) (H : ℕ) (t : ℝ) :=
  series (delay α) (weight α) (eps H) t

variable {α v t : ℝ} {k H : ℕ}

theorem eps_shrinks : Shrinks eps :=
  tendsto_nhdsWithin_iff.mpr ⟨eps_limit,(eventually_gt_atTop 0).mono fun _ h => eps_pos h⟩

lemma level_eq (α : ℝ) : level (delay α) = plateau α := rfl

lemma inactive (ha : 0 < α) (h : ¬ (k = 0 ∨ v < α)) :
    portion (delay α) k v = 0 := by
  obtain ⟨n,l⟩ := not_or.mp h
  have e : delay α v = 1 := min_eq_right ((one_le_div ha).mpr (not_lt.mp l))
  have g : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr n
  unfold portion lengthAt
  rw [e,Nat.cast_add,Nat.cast_one,mul_one,mul_one,
    max_eq_right (by linarith : 1-(k:ℝ) ≤ 0),
    max_eq_right (by linarith : 1-((k:ℝ)+1) ≤ 0),sub_self]

theorem quadratic_layers (ha : 0 < α) : Layers (delay α) (weight α) where
  mq := by unfold delay; fun_prop
  valid v hv := ⟨le_min (div_pos hv.1 ha).le zero_le_one,min_le_right _ _⟩
  mw k := by
    have w : Measurable (W α k) := by
      have c : Continuous (wave k) := by unfold wave; fun_prop
      exact measurable_const.div c.measurable
    unfold weight
    by_cases h : k = 0
    · simpa only [h,true_or,if_true] using w
    simp only [h,false_or]
    exact w.ite (measurableSet_lt measurable_id measurable_const) measurable_const
  positive k v hv p := by
    have h : k = 0 ∨ v < α := by
      by_contra l
      exact p.ne' (inactive ha l)
    rw [weight,if_pos h,W]
    exact div_pos (by unfold peak; positivity) (wave_pos k hv)

theorem quadratic_no_ties (ha : 0 < α) : NoTies (delay α) (weight α) := by
  apply (quadratic_layers ha).no_ties_iff.mpr
  intro k b hb
  filter_upwards [no_ties α k hb,ae_restrict_mem measurableSet_Ioo] with v z hv h
  by_cases g : k = 0 ∨ v < α
  · rw [weight,if_pos g,W,div_eq_iff (wave_pos k hv).ne'] at h
    exact (z h.symm).elim
  exact inactive ha g

theorem strict_eq (ha : 0 < α) : strict (delay α) (weight α) = curve α := by
  funext k b
  rw [strict,curve,level_eq]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  change (if b < weight α k v then portion (delay α) k v else 0) =
    if b * wave k v < peak α k then portion (delay α) k v else 0
  by_cases h : k = 0 ∨ v < α
  · simp only [weight,if_pos h,W,lt_div_iff₀ (wave_pos k hv)]
  simp only [inactive ha h,ite_self]

theorem formula_zero (ha : 0 < α) (hH : 0 < H) : formula α H 0 = 1 :=
  (quadratic_layers ha).exact_series (eps_pos hH)

/-- For the quadratic sweep the error from stopping at J ≥ 1 is
at most α/(2J(J+1)), simultaneously for all nonnegative tolerances. -/
theorem quadratic_tail (ha : 0 < α) (ht : α < 1) (hH : 0 < H) (nn : 0 ≤ t)
    {J : ℕ} (hJ : 0 < J) :
    Summable (retained (delay α) (weight α) (eps H) t) ∧
    formula α H t - (α/2 + ∑ k ∈ Finset.range J, retained (delay α) (weight α) (eps H) t k)
      ∈ Icc (0:ℝ) (α/(2*J*(J+1:ℝ))) := by
  have a := (quadratic_layers ha).tail_bound (eps_pos hH) nn J
  rw [level_eq,plateau_value ha ht,plateau_value ha ht,if_pos rfl,if_neg hJ.ne',
    sub_sub_cancel] at a
  exact a

end Schedule
end Chirp
#print axioms Chirp.Schedule.eps_shrinks
#print axioms Chirp.Schedule.quadratic_layers
#print axioms Chirp.Schedule.quadratic_no_ties
#print axioms Chirp.Schedule.strict_eq
#print axioms Chirp.Schedule.formula_zero
#print axioms Chirp.Schedule.quadratic_tail
