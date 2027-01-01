import PathGeometry
import Transition

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast
open Rect Expansion

variable {α v : ℝ}

/-- Section 3 uses W_m. Our index n is m-1. -/
def W (α : ℝ) (n : ℕ) (v : ℝ) := peak α n / wave n v

def coefficient (α : ℝ) (n : ℕ) (v : ℝ) :=
  pivot n (leadingGain α v) (endpointLead v)

lemma sine_pos (hv : v ∈ Ioo (0:ℝ) 1) : 0 < 2 * Real.sin (Real.pi*v) :=
  mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hv.1)
    (mul_lt_of_lt_one_right Real.pi_pos hv.2))

theorem endpoint_amp (hv : v ∈ Ioo (0:ℝ) 1) :
    ‖endpointLead v‖ = 1/(2*Real.sin (Real.pi*v)) := by
  rw [endpointLead,norm_div,norm_one,norm_sub_rev,Expansion.tone,oscillation,
    Complex.norm_exp_I_mul_ofReal_sub_one,show -2*Real.pi*v/2 = -(Real.pi*v) by ring,
    Real.sin_neg,mul_neg,norm_neg,Real.norm_of_nonneg (sine_pos hv).le]

lemma endpoint_min (hv : v ∈ Ioo (0:ℝ) 1) : 1/2 ≤ ‖endpointLead v‖ := by
  rw [endpoint_amp hv]
  exact one_div_le_one_div_of_le (sine_pos hv) (by linarith [Real.sin_le_one (Real.pi*v)])

theorem gain_amp (hv : v < α) :
    ‖leadingGain α v‖ = 1 / Real.sqrt α := by
  rw [leadingGain,bandGain,if_pos hv,norm_div,phaseQuarter,osc_norm,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _)]

lemma gain_min (ha : 0 < α) (ht : α < 1) (hv : v < α) : 1 ≤ ‖leadingGain α v‖ := by
  rw [gain_amp hv,le_div_iff₀ (Real.sqrt_pos.mpr ha),one_mul]
  exact Real.sqrt_le_one.mpr ht.le

lemma peak_sqrt (ha : 0 < α) (n : ℕ) : peak α n = (Real.sqrt α)^n := by
  rw [peak,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast ha.le]
  congr 1
  ring

/-- Includes the inactive one-position case, with no division by g. -/
theorem coefficient_norm (ha : 0 < α) {n : ℕ} (hv : v ∈ Ioo (0:ℝ) 1)
    (active : 0 < n → v < α) : ‖coefficient α n v‖ = W α n v := by
  rw [coefficient,pivot_sign,norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    norm_pow,norm_pow,endpoint_amp hv,W,peak_sqrt ha,wave]
  by_cases b : n = 0
  · simp [b]
  rw [gain_amp (active (Nat.pos_of_ne_zero b)),div_pow,div_pow,one_pow,one_pow]
  simp only [div_eq_mul_inv,inv_inv,one_mul,mul_comm]

lemma weight_floor (ha : 0 < α) (n : ℕ) (hv : v ∈ Ioo (0:ℝ) 1) :
    peak α n / 2^(n+1) ≤ W α n v := by
  apply div_le_div_of_nonneg_left (by rw [peak_sqrt ha]; positivity) (wave_pos n hv)
  exact pow_le_pow_left₀ (sine_pos hv).le (by linarith [Real.sin_le_one (Real.pi*v)]) _

end Paths
end Chirp
#print axioms Chirp.Paths.endpoint_amp
#print axioms Chirp.Paths.gain_amp
#print axioms Chirp.Paths.coefficient_norm
#print axioms Chirp.Paths.weight_floor
