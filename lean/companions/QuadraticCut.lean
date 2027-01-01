import RankMargin

open MeasureTheory Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
open Expansion

variable {α η : ℝ} {k : ℕ}

/-- Zero correction is admissible at every order, including k = 0. -/
theorem zero_band (ha : 0 < α) (ht : α < 1) (k : ℕ) :
    ∃ l u : ℝ, ReturnBand α k (fun _ => 0) l u := by
  let u := α / (k+2:ℝ)
  have p : 0 < u := by unfold u; positivity
  have b : u < α := div_lt_self ha (by linarith [Nat.cast_nonneg (α := ℝ) k])
  refine ⟨u/2,u,ha,by positivity,b.trans ht,contDiff_const,fun _ _ => rfl,
    fun _ => ⟨b,?_⟩⟩
  unfold u
  rw [← mul_div_assoc]
  exact (div_lt_iff₀ (by positivity : 0 < (k:ℝ)+2)).mpr (by nlinarith)

theorem zero_taps (α : ℝ) (k H : ℕ) :
    correctedTap α k (fun _ => 0) H = chirpTap α H := by
  funext d
  simp [correctedTap,lagCoeff,returnSymbol]

namespace Plan
variable (P : Plan α k) {l u : ℝ} {c : ℝ → ℂ}

theorem sharp_tight (good : P.Good η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ H : ℕ in atTop, P.Ready H ∧
      ∃ (X : P.Space H 0 →ₗᵢ[ℂ] Window H) (Y : P.Space H (-1) →ₗᵢ[ℂ] Window H)
        (K E : Window H →ₗ[ℂ] Window H),
        sampled H (chirpTap α H) = embedded X Y (P.paths H (fun _ => 0)) + K + E ∧
        (finrank ℂ K.range:ℝ) < η*H ∧
        ‖E.toContinuousLinearMap‖ ≤ C/(H:ℝ)^(k+2) := by
  obtain ⟨_,_,R⟩ := zero_band P.parameters.1 P.parameters.2.1 k
  simpa only [zero_taps] using P.tight good R

/-- Return to the ranks and epsilon scale in the displayed equation. -/
theorem paper_bounds (good : P.Good η) (R : ReturnBand α k c l u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ H : ℕ in atTop, P.Ready H ∧
      ∃ (X : P.Space H 0 →ₗᵢ[ℂ] Window H) (Y : P.Space H (-1) →ₗᵢ[ℂ] Window H)
        (K E : Window H →ₗ[ℂ] Window H),
        sampled H (correctedTap α k c H) = embedded X Y (P.paths H c) + K + E ∧
        (finrank ℂ K.range:ℝ) ≤ η*H + C*Real.sqrt H ∧
        ‖E.toContinuousLinearMap‖ ≤ C*(1/Real.sqrt H)^(k+2) := by
  obtain ⟨C,hc,t⟩ := P.tight good R
  refine ⟨C,hc,?_⟩
  filter_upwards [t] with H d
  obtain ⟨h,X,Y,K,E,eq,r,e⟩ := d
  refine ⟨h,X,Y,K,E,eq,r.le.trans (le_add_of_nonneg_right (by positivity)),e.trans ?_⟩
  have t : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H from h.1)
  have s : 0 < Real.sqrt H := lt_of_lt_of_le zero_lt_one (Real.one_le_sqrt.mpr t)
  have v : Real.sqrt H ≤ (H:ℝ) := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg H)]
  rw [show C/(H:ℝ)^(k+2) = C * (1/(H:ℝ))^(k+2) by rw [div_pow,one_pow,mul_one_div]]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (one_div_le_one_div_of_le s v) _) hc

end Plan

/-- Equation (A.1) for the quadratic chirp. One plan for all corrections.
The constants and the starting horizon can depend on the correction.
Here k = j-1, so k+2 = j+1. See Plan.tight for the sharper estimates. -/
theorem quadratic_A1 (ha : 0 < α) (ht : α < 1) (k : ℕ) (he : 0 < η) :
    ∃ P : Plan α k, P.Good η ∧ P.omitted < η ∧
      ∀ (c : ℝ → ℂ) (l u : ℝ), ReturnBand α k c l u →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ H : ℕ in atTop, P.Ready H ∧
        ∃ (X : P.Space H 0 →ₗᵢ[ℂ] Window H) (Y : P.Space H (-1) →ₗᵢ[ℂ] Window H)
          (K E : Window H →ₗ[ℂ] Window H),
          sampled H (correctedTap α k c H) = embedded X Y (P.paths H c) + K + E ∧
          (finrank ℂ K.range:ℝ) ≤ η*H + C*Real.sqrt H ∧
          ‖E.toContinuousLinearMap‖ ≤ C*(1/Real.sqrt H)^(k+2) := by
  obtain ⟨P,g⟩ := plan_exists ha ht k he
  exact ⟨P,g,P.coverage g,fun _ _ _ R => P.paper_bounds g R⟩

/-- The original chirp with no correction or auxiliary support hypothesis. -/
theorem sharp_A1 (ha : 0 < α) (ht : α < 1) (k : ℕ) (he : 0 < η) :
    ∃ P : Plan α k, P.Good η ∧ P.omitted < η ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ H : ℕ in atTop, P.Ready H ∧
        ∃ (X : P.Space H 0 →ₗᵢ[ℂ] Window H) (Y : P.Space H (-1) →ₗᵢ[ℂ] Window H)
          (K E : Window H →ₗ[ℂ] Window H),
          sampled H (chirpTap α H) = embedded X Y (P.paths H (fun _ => 0)) + K + E ∧
          (finrank ℂ K.range:ℝ) < η*H ∧
          ‖E.toContinuousLinearMap‖ ≤ C/(H:ℝ)^(k+2) := by
  obtain ⟨P,g⟩ := plan_exists ha ht k he
  exact ⟨P,g,P.coverage g,P.sharp_tight g⟩

end Rect
end Chirp
#print axioms Chirp.Rect.zero_band
#print axioms Chirp.Rect.zero_taps
#print axioms Chirp.Rect.Plan.sharp_tight
#print axioms Chirp.Rect.Plan.paper_bounds
#print axioms Chirp.Rect.quadratic_A1
#print axioms Chirp.Rect.sharp_A1
