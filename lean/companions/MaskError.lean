import MaskTransfer

open MeasureTheory Set Filter Topology Module
open scoped ContDiff Classical
noncomputable section
namespace Chirp
namespace Correction
open Expansion Rect AddCircle
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩
open Paths
variable {α a b : ℝ} {k H : ℕ} {c : ℝ → ℂ}

/-- The transfer before truncation in the normalized coordinates.
At z = -v its return symbol is evaluated at -v modulo one. -/
def ideal (α : ℝ) (k : ℕ) (c : ℝ → ℂ) (H : ℕ) (z : UnitCircle) :=
  returnScale H k * fourier (H:ℤ) z * returnSymbol α k c H (physical (-z))

theorem ideal_norm (α : ℝ) (k : ℕ) (c : ℝ → ℂ) (H : ℕ) (z : UnitCircle) :
    ‖ideal α k c H z‖ = eps H^(k+1) * ‖c (physical (-z))‖ := by
  simp only [ideal,norm_mul,scale_norm,unit_fourier,returnSymbol,norm_zpow,
    sweepUnit_norm,one_zpow,mul_one]

/-- The sign and reflected argument in the paper's e(-dv) convention.
At zero the circle representative is zero and both ends of c vanish. -/
theorem ideal_interior {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (α : ℝ) (k : ℕ)
    (c : ℝ → ℂ) (H : ℕ) :
    ideal α k c H (-(v:UnitCircle)) =
      returnScale H k * oscillation (-2*Real.pi*H*v) * returnSymbol α k c H (1-v) := by
  rw [ideal,neg_neg,physical_interior hv,← coe_neg,fourier_coe_apply,oscillation]
  congr 3
  push_cast
  ring

theorem transfer_error (R : ReturnBand α k c a b) {N : ℕ} (hn : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 0 < H → ∀ z : UnitCircle,
      ‖transfer (2*H) (normalizedChange α k c H) z - ideal α k c H z‖ ≤
        eps H^(k+1) * (C/(H:ℝ)^N) := by
  obtain ⟨C,hc,t⟩ := R.absolute_tail hn
  refine ⟨C,hc,fun H h z => ?_⟩
  rw [normalized_transfer,ideal,← mul_sub,norm_mul,norm_mul,scale_norm,unit_fourier,mul_one]
  exact mul_le_mul_of_nonneg_left ((truncation_error R (t H h).1 (-z)).trans (t H h).2)
    (pow_pos (eps_pos h) _).le

end Correction
end Chirp
#print axioms Chirp.Correction.ideal_norm
#print axioms Chirp.Correction.ideal_interior
#print axioms Chirp.Correction.transfer_error
