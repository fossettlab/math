import ShapeLimit
import ScheduleQuadratic

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Shape

open Schedule

variable {α : ℝ} (ha : 0 < α) (ht : α < 1)

def quadratic : Sweep where
  p u := α * u
  a _ := 1
  zero := mul_zero _
  band := by simpa only [mul_one] using ht
  regular _ _ := by fun_prop
  rising u _ := by
    rw [((hasDerivAt_id' u).const_mul α).deriv,mul_one]
    exact ha
  smooth _ _ := contDiffAt_const
  nonzero _ _ := one_ne_zero

theorem quadratic_velocity (u : ℝ) : deriv (quadratic ha ht).p u = α :=
  (((hasDerivAt_id' u).const_mul α).deriv).trans (mul_one _)

theorem quadratic_delay {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    (quadratic ha ht).delay v = delay α v := by
  by_cases h : v < α
  · have l := (div_lt_one ha).mpr h
    have w := (quadratic ha ht).delay_p (show v/α ∈ Ioo (0:ℝ) 1 from ⟨div_pos hv.1 ha,l⟩)
    rw [show (quadratic ha ht).p (v/α) = v from mul_div_cancel₀ v ha.ne'] at w
    rw [w,delay,min_eq_left l.le]
  have e : (quadratic ha ht).p 1 = α := mul_one α
  rw [Sweep.delay,e,if_neg (fun a => h a.2),delay,min_eq_right ((one_le_div ha).mpr (not_lt.mp h))]

theorem quadratic_weight (k : ℕ) {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    (quadratic ha ht).weight k v = weight α k v := by
  have e : (quadratic ha ht).p 1 = α := mul_one α
  have g (q : ℝ) : (quadratic ha ht).gain q = 1 / Real.sqrt α := by
    rw [Sweep.gain,quadratic_velocity]
    exact congrArg (· / Real.sqrt α) (norm_one (α := ℂ))
  simp only [Sweep.weight,e,mem_Ioo,and_iff_right hv.1,weight]
  split
  · rw [g,show ‖(quadratic ha ht).a 0‖ = 1 from norm_one,Paths.W,Paths.peak_sqrt ha,
      Chirp.wave,Sweep.chord,div_pow,div_pow,one_pow,one_pow,div_div_eq_mul_div]
    ring
  rfl

theorem quadratic_level : level (quadratic ha ht).delay = plateau α := by
  funext j
  rw [← Schedule.level_eq,level,level]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  simp only [lengthAt,quadratic_delay ha ht hv]

theorem quadratic_curve :
    strict (quadratic ha ht).delay (quadratic ha ht).weight = curve α := by
  funext k b
  rw [← Schedule.strict_eq ha,strict,strict,quadratic_level,level_eq]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  simp only [quadratic_weight ha ht k hv,portion,lengthAt,quadratic_delay ha ht hv]

/-- W_j(p(1/j)) for the quadratic chirp. -/
def center (α : ℝ) (j : ℕ) := Paths.W α (j-1) (α/j)

theorem quadratic_center {j : ℕ} (hj : 2 ≤ j) :
    (quadratic ha ht).center j = center α j := by
  have h := Sweep.center_mem hj
  have w := (quadratic ha ht).inside h
  have l := (quadratic ha ht).active h
  have p : (quadratic ha ht).p (1/(j:ℝ)) = α/j := by
    change α*(1/(j:ℝ)) = α/j
    ring
  rw [Sweep.center,quadratic_weight ha ht _ w,p,weight,
    if_pos (Or.inr (show α/j < α by simpa only [p,show (quadratic ha ht).p 1 = α from mul_one α]
      using l.2))]
  rfl

end Shape
end Chirp
#print axioms Chirp.Shape.quadratic_velocity
#print axioms Chirp.Shape.quadratic_delay
#print axioms Chirp.Shape.quadratic_weight
#print axioms Chirp.Shape.quadratic_level
#print axioms Chirp.Shape.quadratic_curve
#print axioms Chirp.Shape.quadratic_center
