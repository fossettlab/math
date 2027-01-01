import ShapeChart
import ScheduleTies

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Shape

open Schedule
namespace Sweep
variable (S : Sweep)

variable {u v : ℝ} {j k : ℕ}

/-- The magnitudes in Section 2 on the active band. -/
def chord (v : ℝ) := 2 * Real.sin (Real.pi * v)

def gain (q : ℝ) := ‖S.a q‖ / Real.sqrt (deriv S.p q)

/-- W_{k+1}. W₁ includes the whole circle, all later weights
are zero off the active band. -/
def weight (k : ℕ) (v : ℝ) :=
  if k = 0 ∨ v ∈ Ioo 0 (S.p 1) then
    (‖S.a 0‖ / chord v)^(k+1) / S.gain (S.delay v)^k
  else 0

def center (j : ℕ) := S.weight (j-1) (S.p (1/j))

def scale (u : ℝ) := chord (S.p u) * S.gain u

lemma chord_pos (hv : v ∈ Ioo (0:ℝ) 1) : 0 < chord v :=
  mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hv.1)
    (mul_lt_of_lt_one_right Real.pi_pos hv.2))

lemma gain_pos (hu : u ∈ Icc (0:ℝ) 1) : 0 < S.gain u :=
  div_pos (norm_pos_iff.mpr (S.nonzero u hu)) (Real.sqrt_pos.mpr (S.rising u hu))

lemma scale_pos (hu : u ∈ Ioo (0:ℝ) 1) : 0 < S.scale u :=
  mul_pos (chord_pos (S.inside hu)) (S.gain_pos (Ioo_subset_Icc_self hu))

lemma gain_smooth (hu : u ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 1 S.gain u :=
  ((S.smooth u hu).norm ℂ (S.nonzero u hu)).div
    ((S.velocity hu).sqrt (S.rising u hu).ne') (Real.sqrt_pos.mpr (S.rising u hu)).ne'

lemma measurable_gain : Measurable (fun v => S.gain (S.delay v)) := by
  have c : ContinuousOn S.gain (Icc 0 1) :=
    fun _ h => (S.gain_smooth h).continuousAt.continuousWithinAt
  have r (v : ℝ) : S.delay v ∈ Icc (0:ℝ) 1 := ⟨(S.delay_range v).1.le,(S.delay_range v).2⟩
  exact (continuousOn_iff_continuous_restrict.mp c).measurable.comp
    (S.measurable_delay.subtype_mk (h := r))

theorem layers : Layers S.delay S.weight where
  mq := S.measurable_delay
  valid v _ := ⟨(S.delay_range v).1.le,(S.delay_range v).2⟩
  mw k := by
    have m : Measurable chord := by unfold chord; fun_prop
    have a := S.measurable_gain
    have r : Measurable (fun v => (‖S.a 0‖ / chord v)^(k+1) / S.gain (S.delay v)^k) := by
      fun_prop
    unfold weight
    by_cases b : k = 0
    · simpa only [b,true_or,if_true] using r
    simp only [b,false_or]
    exact r.ite measurableSet_Ioo measurable_const
  positive k v hv p := by
    have h : k = 0 ∨ v ∈ Ioo 0 (S.p 1) := by
      by_cases l : k = 0
      · exact Or.inl l
      obtain ⟨x,hx,rfl⟩ := S.chart_support (by omega : 2 ≤ k+1)
        (show portion S.delay (k+1-1) v ≠ 0 from p.ne')
      exact Or.inr (S.active (point_mem (by omega) hx))
    rw [weight,if_pos h]
    exact div_pos (pow_pos (div_pos (norm_pos_iff.mpr (S.nonzero _ left)) (chord_pos hv)) _)
      (pow_pos (S.gain_pos ⟨(S.delay_range _).1.le,(S.delay_range _).2⟩) _)

theorem weight_at (hu : u ∈ Ioo (0:ℝ) 1) (k : ℕ) :
    S.weight k (S.p u) = (‖S.a 0‖ / chord (S.p u))^(k+1) / S.gain u^k := by
  rw [weight,if_pos (Or.inr (S.active hu)),S.delay_p hu]

theorem weight_pos (hu : u ∈ Ioo (0:ℝ) 1) (k : ℕ) : 0 < S.weight k (S.p u) := by
  rw [S.weight_at hu]
  exact div_pos (pow_pos (div_pos (norm_pos_iff.mpr (S.nonzero _ left))
    (chord_pos (S.inside hu))) _) (pow_pos (S.gain_pos (Ioo_subset_Icc_self hu)) _)

lemma center_mem (hj : 2 ≤ j) : 1/(j:ℝ) ∈ Ioo (0:ℝ) 1 := by
  simpa only [point,sub_zero] using point_mem hj (by norm_num : (0:ℝ) ∈ Ioo (-1:ℝ) 1)

theorem center_pos (hj : 2 ≤ j) : 0 < S.center j :=
  S.weight_pos (center_mem hj) _

theorem factor (hu : u ∈ Ioo (0:ℝ) 1) (hj : 1 ≤ j) :
    S.weight (j-1) (S.p u) = S.gain u * (‖S.a 0‖ / S.scale u)^j := by
  have g := (S.gain_pos (Ioo_subset_Icc_self hu)).ne'
  rw [S.weight_at hu,scale,div_mul_eq_div_div,div_pow _ (S.gain u),
    Nat.sub_add_cancel hj,show S.gain u^j = S.gain u * S.gain u^(j-1) by
      rw [← pow_succ',Nat.sub_add_cancel hj]]
  field_simp

end Sweep

end Shape
end Chirp
#print axioms Chirp.Shape.Sweep.layers
#print axioms Chirp.Shape.Sweep.weight_at
#print axioms Chirp.Shape.Sweep.center_pos
#print axioms Chirp.Shape.Sweep.factor
