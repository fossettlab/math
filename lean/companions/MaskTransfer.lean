import MaskReturn
import MaskFIR
import PathSamples

open MeasureTheory Set Filter Topology Module
open scoped ContDiff Classical
noncomputable section
namespace Chirp
namespace Correction
open Expansion Rect AddCircle
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩
open Paths

lemma translate (d : ℤ) (z w : UnitCircle) :
    fourier d (z+w) = fourier d z * fourier d w := by
  simp only [fourier_apply,smul_add,toCircle_add,Circle.coe_mul]

lemma reverse_lag (H d : ℕ) (z : UnitCircle) :
    fourier (d:ℤ) z = fourier (H:ℤ) z * fourier (H-d:ℤ) (-z) := by
  have e : fourier (H-d:ℤ) (-z) = fourier (-(H-d:ℤ)) z := by
    rw [fourier_apply,fourier_apply,smul_neg,neg_smul]
  rw [e,← fourier_add,show (H:ℤ) + -(H-d:ℤ) = d by ring]

lemma translate_tone (α : ℝ) (d : ℕ) :
    (Expansion.tone α ^ d)⁻¹ = fourier (d:ℤ) (α : UnitCircle) := by
  rw [tone_pow,oscillation,← Complex.exp_neg,fourier_coe_apply]
  congr 1
  push_cast
  ring

variable (α : ℝ) (k : ℕ) (c : ℝ → ℂ) (H : ℕ)

def normalizedChange :=
  normalizedTap α k c H - normalizedTap α k (fun _ => 0) H

lemma normalized_at (d : ℕ) :
    normalizedChange α k c H d = modulation α H d * (correctedTap α k c H - chirpTap α H) d := by
  rw [normalizedChange,Pi.sub_apply,normalized_eq,normalized_eq,zero_taps,Pi.sub_apply,mul_sub]

/-- On the circle the lag reversal gives the phase and a reflected
partial Fourier sum. The sum uses exactly the retained coefficients. -/
theorem normalized_transfer (z : UnitCircle) :
    transfer (2*H) (normalizedChange α k c H) z =
      returnScale H k * fourier (H:ℤ) z * partialReturn α k c H (-z) := by
  rw [transfer_apply,partialReturn,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  have ne : modulation α H d ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [modulation_unit]; exact one_ne_zero)
  rw [normalized_at,Pi.sub_apply,tap_difference,mul_inv_cancel_left₀ ne,reverse_lag H d z]
  ring

/-- Undo the physical modulation. Its scalar phase is unitary and the
other factor translates the transfer by α. -/
theorem physical_transfer (z : UnitCircle) :
    transfer (2*H) (correctedTap α k c H - chirpTap α H) z =
      (oscillation (Real.pi*α*H))⁻¹ *
        transfer (2*H) (normalizedChange α k c H) (z+(α:UnitCircle)) := by
  rw [transfer_apply,transfer_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  have p : oscillation (Real.pi*α*H) ≠ 0 := Complex.exp_ne_zero _
  have q : Expansion.tone α ^ d ≠ 0 := pow_ne_zero d (Complex.exp_ne_zero _)
  rw [normalized_at,modulation,translate,← translate_tone]
  field_simp

lemma scale_norm : ‖returnScale H k‖ = eps H^(k+1) := by
  rw [returnScale,norm_pow,Complex.norm_of_nonneg (by positivity),eps]

end Correction
end Chirp
#print axioms Chirp.Correction.reverse_lag
#print axioms Chirp.Correction.normalized_transfer
#print axioms Chirp.Correction.physical_transfer
#print axioms Chirp.Correction.scale_norm
