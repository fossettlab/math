import ReturnTailBound

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast
open Rect Expansion

/-- The complex coefficient in (5), with k = j-1. -/
def criticalTerm (α v : ℝ) (k : ℕ) (c : ℂ) := c + coefficient α k v

theorem critical_formula (α v : ℝ) (k : ℕ) (c : ℂ) :
    criticalTerm α v k c =
      c + (-1:ℂ)^k * (endpointLead v)^(k+1) / (leadingGain α v)^k := by
  rw [criticalTerm,coefficient,pivot_sign]

namespace ReturnData
variable {I O : Finset ℤ} {n k : ℕ} {α v B M e : ℝ} {g d c : ℂ}
  (r : ReturnData I O n k α v B M e g d c)
include r

theorem signed_residual (hk : n = k) :
    ‖remnant n k g d (stepSize k e c) - (e:ℂ)^(k+1) * criticalTerm α v k c‖ ≤
      M * e^(k+3) := by
  subst k
  rw [remnant,if_pos rfl,criticalTerm,stepSize,mul_add,add_comm ((e:ℂ)^(n+1)*c),
    add_sub_add_right_eq_sub]
  exact r.toPoint.signed.trans (mul_le_mul_of_nonneg_right r.order (pow_nonneg r.ep.le _))

theorem critical_weak (hk : n = k) :
    |(rectanglePath I O k g d (stepSize k e c)).singularValues n -
      e^(k+1)*‖criticalTerm α v k c‖| ≤
      (max (upperCost M) (lowerCost M)+M) * e^(k+2) := by
  subst k
  let z := stepSize n e c
  let A := rectanglePath I O n g d z
  have p := r.ep
  have m := r.mp
  have err := (abs_norm_sub_norm_le _ _).trans (r.signed_residual rfl)
  rw [norm_mul ((e:ℂ)^(n+1)),norm_pow,Complex.norm_of_nonneg p.le] at err
  have s : |A.singularValues n - ‖remnant n n g d z‖| ≤
      max (upperCost M) (lowerCost M)*e^(n+2) := by
    rw [abs_le]
    constructor
    · have q := r.shape.resonant_lower (z := z) r.gap r.toPoint.small
      have t := (r.resonant_cost rfl).trans (mul_le_mul_of_nonneg_right
        (le_max_right (upperCost M) (lowerCost M)) (by positivity))
      rw [remnant,if_pos rfl]
      unfold A z at *
      linarith
    · exact sub_le_iff_le_add'.mpr ((r.upper_weak le_rfl).trans
        (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (by positivity)) _))
  rw [add_mul]
  have f := err.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one p.le r.rates.unit (by omega : n+2 ≤ n+3)) m.le)
  exact (abs_sub_le _ _ _).trans (add_le_add s f)

end ReturnData

end Paths
end Chirp
#print axioms Chirp.Paths.critical_formula
#print axioms Chirp.Paths.ReturnData.signed_residual
#print axioms Chirp.Paths.ReturnData.critical_weak
