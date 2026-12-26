import MaskError
import MaskCancellation

open MeasureTheory Set Filter Topology Module
open scoped ContDiff Classical
noncomputable section
namespace Chirp
namespace Correction
open Expansion Rect Paths Counts

/-- Joint certificate for the two conventions for frequency, and for
the difference of the actual convolutions on the full sequence. -/
structure Gain (α : ℝ) (k : ℕ) (c : ℝ → ℂ) (H : ℕ) (B : ℝ) : Prop where
  normalized : ∀ z, ‖transfer (2*H) (normalizedChange α k c H) z‖ ≤ B
  physical : ∀ z, ‖transfer (2*H) (correctedTap α k c H - chirpTap α H) z‖ ≤ B
  sequence : ∀ x : Lattice,
    ‖fir (2*H) (correctedTap α k c H) x - fir (2*H) (chirpTap α H) x‖ ≤ B * ‖x‖

variable {α a b : ℝ} {k H : ℕ} {c : ℝ → ℂ}

theorem gain_of_normalized {B : ℝ}
    (h : ∀ z, ‖transfer (2*H) (normalizedChange α k c H) z‖ ≤ B) :
    Gain α k c H B := by
  have p (z : UnitCircle) :
      ‖transfer (2*H) (correctedTap α k c H - chirpTap α H) z‖ ≤ B := by
    rw [physical_transfer,norm_mul,norm_inv,osc_norm,inv_one,one_mul]
    exact h _
  refine ⟨h,p,fun x => ?_⟩
  rw [fir_sub]
  exact fir_gain _ _ _ p

namespace Design
variable {α b δ ν η v l u : ℝ} {k H : ℕ} (D : Design α k b δ)

theorem gain {N : ℕ} (hn : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 0 < H →
      Gain α k D.c H ((b-δ+C/(H:ℝ)^N)*eps H^(k+1)) := by
  obtain ⟨C,hc,e⟩ := transfer_error D.band hn
  refine ⟨C,hc,fun H h => gain_of_normalized fun z => ?_⟩
  apply (norm_le_norm_sub_add _ (ideal α k D.c H z)).trans
  rw [ideal_norm]
  have t := mul_le_mul_of_nonneg_left (D.budget (Expansion.physical (-z)))
    (pow_pos (eps_pos h) (k+1)).le
  linarith [e H h z]

/-- Retain a fixed positive part of the gain margin for the next step. -/
theorem gain_slack :
    ∀ᶠ H : ℕ in atTop, Gain α k D.c H ((b-δ/2)*eps H^(k+1)) := by
  obtain ⟨C,_,g⟩ := D.gain (N := 1) zero_lt_one
  have t : Tendsto (fun H : ℕ => C/(H:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),
    t.eventually (gt_mem_nhds (half_pos D.margin))] with H h p
  apply gain_of_normalized
  intro z
  apply ((g H h).normalized z).trans
  apply mul_le_mul_of_nonneg_right _ (pow_pos (eps_pos h) _).le
  rw [pow_one]
  change C/(H:ℝ) < δ/2 at p
  linarith

end Design
end Correction
end Chirp
#print axioms Chirp.Correction.Design.gain
#print axioms Chirp.Correction.Design.gain_slack
#print axioms Chirp.Correction.gain_of_normalized
