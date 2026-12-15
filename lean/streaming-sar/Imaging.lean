import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Finset

-- Each column of the implemented map is compared to the corresponding direct column.
theorem image_budget {ι Y : Type} [Fintype ι] [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] (u : ι → ℂ) (A B : ι → Y) :
    ‖∑ i, u i • B i - ∑ i, u i • A i‖ ^ 2 ≤
      (∑ i, ‖u i‖ ^ 2) * (∑ i, ‖B i - A i‖ ^ 2) := by
  rw [← sum_sub_distrib]
  simp_rw [← smul_sub]
  have h := norm_sum_le (univ : Finset ι) (fun i => u i • (B i - A i))
  simp only [norm_smul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖u i‖) (fun i => ‖B i - A i‖))

theorem node_margin (beta err : ℝ) (gain : 5.72 < beta)
    (node : err * 0.984 ≤ 0.2802) : err < beta / 20 := by
  linarith

theorem signed_margin (a : ℝ) (ha : 0 ≤ a)
    (h : 0.085 - 0.000022 ≤ a^2) :
    1.000001 * 0.29 < a - 0.0000001 := by
  nlinarith

theorem state_gap : 2 * (64 * (38 + 36 + 34 + 33)) < 3 * (10240 - 4201 : ℕ) := by
  norm_num

#print axioms image_budget
#print axioms node_margin
#print axioms signed_margin
#print axioms state_gap
