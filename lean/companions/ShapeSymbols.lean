import ShapeWeight
import PathWeight

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Shape

open Schedule
namespace Sweep
variable (S : Sweep)

open Expansion

/-- Specialize from a phase f with slope p as in Section 2. The
additive constant in f does not enter any of the symbols below. -/
def ofPhase (f : ℝ → ℝ) (a : ℝ → ℂ)
    (hf : ∀ q ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 3 f q)
    (ha : ∀ q ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 a q)
    (hn : ∀ q ∈ Icc (0:ℝ) 1, a q ≠ 0) (h0 : deriv f 0 = 0)
    (h1 : deriv f 1 < 1) (hp : ∀ q ∈ Icc (0:ℝ) 1, 0 < deriv (deriv f) q) : Sweep :=
  ⟨deriv f,a,h0,h1,fun q h => (hf q h).derivWithin (by norm_num),hp,ha,hn⟩

def D (v : ℝ) := S.a 0 / (1 - Expansion.tone v)

def g (v : ℝ) :=
  if v ∈ Ioo 0 (S.p 1) then
    phaseQuarter * S.a (S.delay v) / Real.sqrt (deriv S.p (S.delay v))
  else 0

/-- One-based Section 2 weight, including W₁ on the inactive interval. -/
def W (j : ℕ) (v : ℝ) :=
  if j = 1 then ‖S.D v‖
  else if v ∈ Ioo 0 (S.p 1) then ‖S.D v‖^j / ‖S.g v‖^(j-1)
  else 0

def B (j : ℕ) := S.W j (S.p (1/j))

def F (j : ℕ) (b : ℝ) :=
  level S.delay (j-1) +
    ∫ v in Ioo (0:ℝ) 1, if b < S.W j v then portion S.delay (j-1) v else 0

def Fweak (j : ℕ) (b : ℝ) :=
  level S.delay (j-1) +
    ∫ v in Ioo (0:ℝ) 1, if b ≤ S.W j v then portion S.delay (j-1) v else 0

variable {v : ℝ} {j : ℕ}

theorem D_norm (hv : v ∈ Ioo (0:ℝ) 1) : ‖S.D v‖ = ‖S.a 0‖ / chord v := by
  rw [show S.D v = S.a 0 * endpointLead v by rw [D,endpointLead,mul_one_div],
    norm_mul,Paths.endpoint_amp hv,mul_one_div]
  rfl

theorem g_norm (hv : v ∈ Ioo (0:ℝ) (S.p 1)) : ‖S.g v‖ = S.gain (S.delay v) := by
  rw [g,if_pos hv,norm_div,norm_mul,phaseQuarter,osc_norm,one_mul,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  rfl

theorem W_eq (hj : 1 ≤ j) (hv : v ∈ Ioo (0:ℝ) 1) :
    S.W j v = S.weight (j-1) v := by
  rw [W,weight,Nat.sub_add_cancel hj,S.D_norm hv]
  by_cases e : j = 1
  · subst j; simp
  have n : j-1 ≠ 0 := by omega
  simp only [if_neg e,n,false_or]
  split
  · rw [S.g_norm ‹_›]
  rfl

theorem B_eq (hj : 2 ≤ j) : S.B j = S.center j :=
  S.W_eq (by omega) (S.inside (center_mem hj))

theorem F_eq (hj : 1 ≤ j) (b : ℝ) :
    S.F j b = strict S.delay S.weight (j-1) b := by
  rw [F,strict]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  simp only [S.W_eq hj hv]

theorem Fweak_eq (hj : 1 ≤ j) (b : ℝ) :
    S.Fweak j b = weak S.delay S.weight (j-1) b := by
  rw [Fweak,weak]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  simp only [S.W_eq hj hv]

end Sweep

end Shape
end Chirp
#print axioms Chirp.Shape.Sweep.D_norm
#print axioms Chirp.Shape.Sweep.g_norm
#print axioms Chirp.Shape.Sweep.W_eq
#print axioms Chirp.Shape.Sweep.B_eq
#print axioms Chirp.Shape.Sweep.F_eq
#print axioms Chirp.Shape.Sweep.Fweak_eq
