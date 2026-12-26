import MaskLags

open MeasureTheory Set Filter Topology Module
open scoped ContDiff Classical
noncomputable section
namespace Chirp
namespace Correction
open Expansion Rect AddCircle
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩
variable {α a b : ℝ} {k H : ℕ} {c : ℝ → ℂ}
open ReturnBand

def partialReturn (α : ℝ) (k : ℕ) (c : ℝ → ℂ) (H : ℕ) (z : UnitCircle) : ℂ :=
  ∑ d ∈ Finset.range (2*H+1),
    kept H k (returnSymbol α k c H) (H-d:ℤ) * fourier (H-d:ℤ) z

lemma split_coeff (α : ℝ) (k : ℕ) (c : ℝ → ℂ) (H : ℕ) (l : ℤ) :
    lagCoeff (returnSymbol α k c H) l =
      kept H k (returnSymbol α k c H) l + discarded α k c H l := by
  unfold kept discarded
  split <;> simp

variable (R : ReturnBand α k c a b)
include R

theorem return_continuous (H : ℕ) :
    Continuous (fun z : UnitCircle => returnSymbol α k c H (physical z)) := by
  have e : returnSymbol α k c H 0 = returnSymbol α k c H 1 := by
    simp only [returnSymbol,R.supp 0 (fun m => R.lo.not_ge m.1),
      R.supp 1 (fun m => R.hi.not_ge m.2),zero_mul]
  have h : Continuous (returnSymbol α k c H) := by
    rw [funext (R.phase H)]
    have := R.smooth.continuous
    unfold quadratic oscillation
    fun_prop
  exact (liftIco_zero_continuous e h.continuousOn).comp continuous_neg

/-- Recover the untruncated symbol pointwise, including the periodic seam. -/
theorem return_sum (t : Summable (fun l => ‖discarded α k c H l‖)) (z : UnitCircle) :
    HasSum (fun l => lagCoeff (returnSymbol α k c H) l * fourier l z)
      (returnSymbol α k c H (physical z)) := by
  let d : C(UnitCircle,ℂ) := ⟨_,return_continuous R H⟩
  have eq : fourierCoeff d = lagCoeff (returnSymbol α k c H) :=
    funext (reflected_coeff (returnSymbol α k c H))
  have s : Summable (fourierCoeff d) := by
    rw [eq,funext (split_coeff α k c H)]
    exact (finite_lags (H := H) (k := k) (f := kept H k (returnSymbol α k c H))
      (fun _ m => if_neg m)).summable.add t.of_norm
  have r := has_pointwise_sum_fourier_series_of_summable s z
  simp only [smul_eq_mul,eq] at r
  exact r

theorem truncation_error (t : Summable (fun l => ‖discarded α k c H l‖)) (z : UnitCircle) :
    ‖partialReturn α k c H z - returnSymbol α k c H (physical z)‖ ≤
      ∑' l, ‖discarded α k c H l‖ := by
  have r := (return_sum R t z).sub (kept_sum H k (returnSymbol α k c H) z)
  simp_rw [split_coeff α k c H,add_mul,add_sub_cancel_left] at r
  have e : (fun l => ‖discarded α k c H l * fourier l z‖) =
      fun l => ‖discarded α k c H l‖ := by
    simp only [norm_mul,unit_fourier,mul_one]
  rw [norm_sub_rev,partialReturn,← r.tsum_eq,← e]
  exact norm_tsum_le_tsum_norm (e.symm ▸ t)

end Correction
end Chirp
#print axioms Chirp.Correction.return_continuous
#print axioms Chirp.Correction.return_sum
#print axioms Chirp.Correction.truncation_error
