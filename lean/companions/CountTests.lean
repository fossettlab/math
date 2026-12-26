import CountIntegrals
import PathDecision

open Module MeasureTheory Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Counts
open Forecast Rect Expansion Paths

/-- A frequency test and the mass it gives over the entire phase domain. -/
structure Rule (α : ℝ) (k : ℕ) (g : ℝ → ℝ) (L : ℝ) : Prop where
  unit : ∀ v, g v ∈ Icc (0:ℝ) 1
  integrable : IntegrableOn g (Ioo 0 1)
  regular : ∀ {I : Seg}, I.pts ⊆ Ioo (0:ℝ) 1 → I.Test g
  total : IntegrableOn (densityAt α k g) (Ioo 0 1) ∧
    (∫ v in Ioo (0:ℝ) 1, densityAt α k g v) = L

variable {α b v L : ℝ} {k : ℕ} {g : ℝ → ℝ}

/-- The zero-measure tie theorem enters through threshold_test. -/
theorem strict_rule (α : ℝ) (k : ℕ) (hb : 0 < b) :
    Rule α k (test α k b) (curve α k b) where
  unit v := by unfold test; split <;> simp
  integrable := ((const_int 0 1 1).mono_set Ioo_subset_Ico_self).indicator
    (test_measurable α k b)
  regular h := threshold_test h k hb
  total := density_integral α k b

theorem zero_rule (α : ℝ) (k : ℕ) : Rule α k (fun _ => 0) (plateau α k) where
  unit _ := by simp
  integrable := (const_int 0 1 0).mono_set Ioo_subset_Ico_self
  regular _ := ⟨⟨0,le_rfl,fun _ _ => by simp⟩,Eventually.of_forall fun _ =>
    continuousWithinAt_const⟩
  total := by
    have c := (const_int 0 1 1).mono_set Ioo_subset_Ico_self
    unfold densityAt
    simp only [mul_zero,add_zero]
    refine ⟨c.sub (tail_int _ _),?_⟩
    rw [integral_sub c (tail_int _ _),setIntegral_const,Real.volume_real_Ioo]
    norm_num [plateau]

theorem Rule.score_test (u : Rule α k g L) {I : Seg} (h : I.pts ⊆ Ioo (0:ℝ) 1) (n : ℕ) :
    I.Test (fun v => score k n (g v)) := by
  refine ⟨⟨n+1,by positivity,fun v _ => ?_⟩,?_⟩
  · obtain ⟨l,r⟩ := score_bounds k n (u.unit v)
    rwa [Real.norm_eq_abs,abs_of_nonneg l]
  filter_upwards [(u.regular h).regular] with v hv
  exact continuousWithinAt_const.add (continuousWithinAt_const.mul hv)

lemma Rule.score_int (u : Rule α k g L) (n : ℕ) :
    IntegrableOn (fun v => score k n (g v)) (Ioo 0 1) :=
  ((const_int 0 1 ((n:ℝ)+1-flag k n)).mono_set Ioo_subset_Ico_self).add
    (u.integrable.const_mul (flag k n - flag (k+1) n))

theorem prediction_score (hv : v ∈ Ioo (0:ℝ) 1) (α b : ℝ) (k n : ℕ) :
    (prediction α n k v b:ℝ) = score k n (test α k b v) := by
  rw [score_cases,prediction]
  rcases lt_trichotomy n k with h|rfl|h
  · simp [h]
  · by_cases a : contributes α n b v <;> simp [test_weight hv,test,a]
  simp [h.not_gt,h.ne']

lemma strong_score (n : ℕ) : score 0 n 0 = n := by
  rw [score_cases]
  simp

end Counts
end Chirp
#print axioms Chirp.Counts.strict_rule
#print axioms Chirp.Counts.zero_rule
#print axioms Chirp.Counts.Rule.score_test
#print axioms Chirp.Counts.prediction_score
#print axioms Chirp.Counts.strong_score
