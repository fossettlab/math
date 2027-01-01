import CorrectedSpectrum
import PathThreshold

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast
open Rect Expansion

namespace Corrected
variable {I O : Finset ℤ} {A : Coeff I →ₗ[ℂ] Coeff O} {α v e C b : ℝ}
  {n k : ℕ} {g c : ℂ} (s : Corrected A n k α v e C g c) (h : Small C b e)
include s h

lemma decision (away : n = k → C*e < |‖criticalTerm α v k c‖ - b|) :
    b*e^(k+1) < A.singularValues n ↔
      n < k ∨ (n = k ∧ b < ‖criticalTerm α v k c‖) := by
  have p := h.pos
  have hb := h.level
  have l := zero_lt_one.trans_le h.big
  rcases lt_trichotomy n k with a|rfl|a
  · have t : e^(k+1) ≤ e^(n+2) := pow_le_pow_of_le_one p.le h.unit (by omega)
    have w := mul_le_mul_of_nonneg_left t hb.le
    have z := (abs_le.mp (s.short a)).1
    rw [pow_succ e (n+1)] at w z
    have b0 : b*e + C*e < W α n v := by linarith [h.short,s.weight_lower]
    exact iff_of_true (by linarith [mul_lt_mul_of_pos_left b0 (by positivity : 0 < e^(n+1))])
      (.inl a)
  · simp only [lt_self_iff_false,true_and,false_or]
    obtain ⟨u,t⟩ := abs_le.mp (s.critical rfl)
    rw [pow_succ e (n+1)] at u t
    rcases lt_abs.mp (away rfl) with z|z
    · have b0 := mul_lt_mul_of_pos_left z (by positivity : 0 < e^(n+1))
      exact iff_of_true (by linarith) (by nlinarith)
    exact iff_of_false (by
      intro m
      linarith [mul_lt_mul_of_pos_left z (by positivity : 0 < e^(n+1))]) (by nlinarith)
  have w := s.long a
  rw [pow_succ e (k+1)] at w
  have u : C*e < b := by nlinarith [h.long]
  exact iff_of_false (by
    intro m
    linarith [mul_lt_mul_of_pos_left u (by positivity : 0 < e^(k+1))]) (by omega)

/-- The exact count for a corrected path off its own tie band.
It depends on the modulus of the signed sum, including the phase of c. -/
theorem exact_count (away : n = k → C*e < |‖criticalTerm α v k c‖ - b|) :
    Fintype.card (active A (b*e^(k+1))) =
      if n < k ∨ (n = k ∧ b < ‖criticalTerm α v k c‖) then n+1 else n := by
  have p := h.pos
  have hb := h.level
  have cp := zero_lt_one.trans_le h.big
  have w (i : ℕ) := gt_iff (n := i) A (by positivity : 0 ≤ b*e^(k+1))
  split
  · rename_i a
    apply le_antisymm _ ((w n).mp ((s.decision h away).mpr a))
    by_contra! u
    have r := s.tail _ (Nat.lt_succ_self n)
    rw [pow_succ e (k+1)] at r
    have z : C*e < b := by nlinarith [h.long]
    linarith [(w (n+1)).mpr u,mul_lt_mul_of_pos_left z (by positivity : 0 < e^(k+1))]
  rename_i a
  apply le_antisymm (not_lt.mp (fun u => a ((s.decision h away).mp ((w n).mpr u))))
  by_cases t : n = 0
  · exact t ▸ Nat.zero_le _
  have q := s.gap (Nat.pos_of_ne_zero t)
  have m := (abs_le.mp (s.strong (n-1) (by omega))).1
  have u : b*e^(k+1) < A.singularValues (n-1) := by
    linarith [h.strong,mul_le_mul_of_nonneg_left (power_bound p.le h.unit k) hb.le]
  have := (w (n-1)).mp u
  omega

end Corrected

end Paths
end Chirp
#print axioms Chirp.Paths.Corrected.exact_count
