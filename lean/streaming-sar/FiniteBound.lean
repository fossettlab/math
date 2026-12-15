import Energy
import Windows

open Finset

/-- A common output cannot approximate both antipodal forecasts.
The existence of a collision for small encoders is a separate topological premise. -/
theorem opposite_forecasts {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x y : V) (τ : ℝ) (large : τ < ‖x‖)
    (left : ‖x - y‖ ≤ τ) (right : ‖-x - y‖ ≤ τ) : False := by
  have h := norm_sub_le (x - y) (-x - y)
  rw [sub_sub_sub_cancel_right, sub_neg_eq_add, ← two_smul ℝ, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  linarith

/-- A local residual estimate controls total emitted squared error at every horizon. -/
theorem finite_stream_error (energy emitted residual input : ℕ → ℝ)
    (M N : ℕ) (cutoff τ : ℝ) (init : energy 0 = 0)
    (pos : ∀ t, 0 ≤ energy t) (pin : ∀ t, 0 ≤ input t)
    (step : ∀ t, energy (t+1) + emitted t ≤ energy t + residual t)
    (localBound : ∀ t, residual t ≤ cutoff^2 *
      ∑ j ∈ range M, if j ≤ t then input (t-j) else 0)
    (budget : cutoff^2 * M ≤ τ^2) :
    ∑ t ∈ range N, emitted t ≤ τ^2 * ∑ t ∈ range N, input t := by
  apply (forecast_budget energy emitted residual init pos step N).trans
  apply (sum_le_sum (s := range N) (fun t _ => localBound t)).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (history_energy N M input pin) (sq_nonneg cutoff)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right budget (sum_nonneg fun i _ => pin i)

#print axioms opposite_forecasts
#print axioms finite_stream_error
