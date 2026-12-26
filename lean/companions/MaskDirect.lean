import MaskGain
import HankelCount

open MeasureTheory Set Filter Topology Module
open scoped ContDiff Classical
noncomputable section
namespace Chirp
namespace Correction
open Expansion Rect Paths Counts
variable {α a b : ℝ} {k H : ℕ} {c : ℝ → ℂ}

/-- Restore the shared scalar direct term of Section 1. -/
def withDirect (d : ℂ) (h : ℕ → ℂ) (l : ℕ) := if l = 0 then d else h l

theorem direct_hankel (d : ℂ) (h : ℕ → ℂ) (M : ℕ) :
    hankel M (withDirect d h) = hankel M h := by
  simp [hankel,withDirect]

theorem original_padding (d : ℂ) (α : ℝ) (H : ℕ) (x : Lattice) :
    fir (2*H) (withDirect d (chirpTap α H)) x = fir H (withDirect d (chirpTap α H)) x := by
  apply lp.ext
  funext n
  rw [fir_apply,fir_apply]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro l _ a
  rw [Finset.mem_range] at a
  simp only [withDirect,if_neg (show l ≠ 0 by omega),chirpTap,
    if_neg (show ¬(0 < l ∧ l ≤ H) by omega),zero_mul]

/-- In particular the gain compares an FIR through 2H to the original
FIR through H, with their direct taps present on both sides. -/
theorem Gain.direct {B : ℝ} (u : Gain α k c H B) (d : ℂ) (x : Lattice) :
    ‖fir (2*H) (withDirect d (correctedTap α k c H)) x -
      fir H (withDirect d (chirpTap α H)) x‖ ≤ B * ‖x‖ := by
  have e : withDirect d (correctedTap α k c H) - withDirect d (chirpTap α H) =
      correctedTap α k c H - chirpTap α H := by
    funext l
    by_cases p : l = 0
    · have h : correctedTap α k c H l = chirpTap α H l :=
        Classical.byContradiction fun m => (tap_support m).1.ne' p
      simp only [Pi.sub_apply,withDirect,h,sub_self]
    simp [withDirect,p]
  rw [← original_padding,fir_sub,e]
  exact fir_gain _ _ _ u.physical

end Correction
end Chirp
#print axioms Chirp.Correction.direct_hankel
#print axioms Chirp.Correction.original_padding
#print axioms Chirp.Correction.Gain.direct
