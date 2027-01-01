import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

open Set
open scoped ContDiff
noncomputable section
namespace Chirp
namespace Correction

/-- The unscaled flat exponential used in the transition of Section 4. -/
def theta (b δ x : ℝ) :=
  expNegInvGlue (b-δ-x) / (expNegInvGlue (b-δ-x) + expNegInvGlue (x-b+2*δ))

open expNegInvGlue
variable {b δ x : ℝ}

theorem denom_pos (b x : ℝ) (h : 0 < δ) :
    0 < expNegInvGlue (b-δ-x) + expNegInvGlue (x-b+2*δ) := by
  rcases lt_or_ge x (b-δ) with l|l
  · exact add_pos_of_pos_of_nonneg (pos_of_pos (sub_pos.mpr l)) (nonneg _)
  exact add_pos_of_nonneg_of_pos (nonneg _) (pos_of_pos (by linarith))

theorem theta_smooth (b : ℝ) (h : 0 < δ) : ContDiff ℝ ∞ (theta b δ) := by
  have f : ContDiff ℝ ∞ (fun x => expNegInvGlue (b-δ-x)) :=
    expNegInvGlue.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => b-δ-x))
  have g : ContDiff ℝ ∞ (fun x => expNegInvGlue (x-b+2*δ)) :=
    expNegInvGlue.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => x-b+2*δ))
  exact f.div (f.add g) (fun x => (denom_pos b x h).ne')

theorem theta_range (b x : ℝ) (h : 0 < δ) : theta b δ x ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (nonneg _) (denom_pos _ _ h).le,
    (div_le_one (denom_pos _ _ h)).mpr (le_add_of_nonneg_right (nonneg _))⟩

theorem theta_zero (h : 0 < δ) : theta b δ x = 0 ↔ b-δ ≤ x := by
  rw [theta,div_eq_zero_iff]
  simp only [zero_iff_nonpos,(denom_pos b x h).ne',or_false,sub_nonpos]

theorem theta_one (h : 0 < δ) : theta b δ x = 1 ↔ x ≤ b-2*δ := by
  rw [theta,div_eq_one_iff_eq (denom_pos b x h).ne',left_eq_add,zero_iff_nonpos]
  constructor <;> intro t <;> linarith

end Correction
end Chirp
#print axioms Chirp.Correction.denom_pos
#print axioms Chirp.Correction.theta_smooth
#print axioms Chirp.Correction.theta_range
#print axioms Chirp.Correction.theta_zero
#print axioms Chirp.Correction.theta_one
