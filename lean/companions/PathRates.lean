import PathWeight

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast
open Rect Expansion

/-- Small-scale bounds for the two scalar factors in equation (4).
Complex division is total. Both ratios are zero on inactive tiles. -/
structure Rates (B e : ℝ) (g d G D : ℂ) : Prop where
  big : 1 ≤ B
  pos : 0 < e
  small : B*e ≤ 1
  gap : g = 0 ∨ 1/2 ≤ ‖g‖
  stationary : ‖g-G‖ ≤ B*e^2
  size : ‖d‖ ≤ B*e
  lead : ‖D‖ ≤ B
  error : ‖d-e*D‖ ≤ B*e^3
  ratio : ‖-d/g‖ ≤ B*e
  main : ‖-D/G‖ ≤ B
  shift : ‖-d/g-e*(-D/G)‖ ≤ B*e^3

namespace Rates
variable {B e : ℝ} {g d G D : ℂ} (h : Rates B e g d G D)

include h

lemma bp : 0 < B := zero_lt_one.trans_le h.big

lemma unit : e ≤ 1 := (le_mul_of_one_le_left h.pos.le h.big).trans h.small

theorem main_bound (n : ℕ) : ‖pivot n G D‖ ≤ B^(n+1) := by
  rw [pivot_norm,pow_succ']
  exact mul_le_mul h.lead (pow_le_pow_left₀ (norm_nonneg _) h.main n) (by positivity) h.bp.le

theorem size_bound (n : ℕ) : ‖pivot n g d‖ ≤ B^(n+1)*e^(n+1) := by
  rw [pivot_norm,← mul_pow,pow_succ']
  exact mul_le_mul h.size (pow_le_pow_left₀ (norm_nonneg _) h.ratio n)
    (by positivity) (mul_nonneg h.bp.le h.pos.le)

/-- Upgrade the first-row residual to the signed leading coefficient.
The error is two powers smaller in e, uniformly at each fixed order. -/
theorem leading_error (n : ℕ) :
    ‖pivot n g d - (e:ℂ)^(n+1) * pivot n G D‖ ≤
      (n+1:ℝ) * B^(n+1) * e^(n+3) := by
  have bp := h.bp
  have ep := h.pos
  induction n with
  | zero => simpa [pivot] using h.error
  | succ n ih =>
    have next (a b : ℂ) : pivot (n+1) a b = pivot n a b * (-b/a) := by
      rw [pivot,pivot,pow_succ,mul_assoc]
    have m : ‖(e:ℂ)^(n+1) * pivot n G D‖ ≤ e^(n+1)*B^(n+1) := by
      rw [norm_mul,norm_pow,Complex.norm_of_nonneg ep.le]
      exact mul_le_mul_of_nonneg_left (h.main_bound n) (by positivity)
    rw [next,next,pow_succ _ (n+1)]
    calc
      _ = ‖(pivot n g d - (e:ℂ)^(n+1) * pivot n G D) * (-d/g) +
          ((e:ℂ)^(n+1) * pivot n G D) * (-d/g-e*(-D/G))‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by
        rw [norm_mul,norm_mul]
        exact (add_le_add (mul_le_mul ih h.ratio (norm_nonneg _) (by positivity))
          (mul_le_mul m h.shift (norm_nonneg _) (by positivity))).trans_eq (by push_cast; ring))

end Rates

end Paths
end Chirp
#print axioms Chirp.Paths.Rates.main_bound
#print axioms Chirp.Paths.Rates.size_bound
#print axioms Chirp.Paths.Rates.leading_error
