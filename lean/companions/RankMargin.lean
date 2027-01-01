import FullAssembly

open MeasureTheory Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
open Expansion

namespace Plan
variable {α η : ℝ} {k : ℕ} (P : Plan α k) {w : ℝ} {a : ℤ} {H p : ℕ}
  {l u : ℝ} {c : ℝ → ℂ}

/-- Normalizing the finite rank allowance removes just the edit cost in
the limit. The limiting deficit is the omitted *input* multiplicity. -/
theorem rank_limit (B : ℝ) :
    Tendsto (fun H : ℕ => (2*(H:ℝ) - P.columns 0 H + B*Real.sqrt H) / H) atTop
      (𝓝 (2-P.mass 0)) := by
  have t : Tendsto (fun H : ℕ => B / Real.sqrt H) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have u := ((tendsto_const_nhds (x := (2:ℝ))).sub (P.column_limit 0)).add t
  rw [add_zero] at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with H h
  have e : 0 < (H:ℝ) := by exact_mod_cast h
  have z : B / Real.sqrt H = B*Real.sqrt H / (H:ℝ) := by
    apply (div_eq_div_iff (by positivity) e.ne').mpr
    rw [mul_assoc,← sq,Real.sq_sqrt e.le]
  rw [z,add_div,sub_div,mul_div_cancel_right₀ _ e.ne']

theorem rank_margin (good : P.Good η) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, 2*(H:ℝ) - P.columns 0 H + B*Real.sqrt H < η*H := by
  have m : 2-P.mass 0 < η := by
    linarith [P.coverage good,P.omitted_eq,(P.deficit good (.inr rfl : edge (-1))).1]
  filter_upwards [eventually_gt_atTop (0:ℕ),(P.rank_limit B).eventually
    (gt_mem_nhds m)] with H h e
  exact (div_lt_iff₀ (by positivity : 0 < (H:ℝ))).mp e

/-- The strict weighted guard budget absorbs the square-root term for
large H, with exactly the same rectangles. No second choice of η. -/
theorem tight (good : P.Good η) (R : ReturnBand α k c l u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ H : ℕ in atTop, P.Ready H ∧
      ∃ (X : P.Space H 0 →ₗᵢ[ℂ] Window H) (Y : P.Space H (-1) →ₗᵢ[ℂ] Window H)
        (K E : Window H →ₗ[ℂ] Window H),
        sampled H (correctedTap α k c H) = embedded X Y (P.paths H c) + K + E ∧
        (finrank ℂ K.range:ℝ) < η*H ∧
        ‖E.toContinuousLinearMap‖ ≤ C/(H:ℝ)^(k+2) := by
  obtain ⟨B,C,_,hc,f⟩ := P.physical_assembly R
  refine ⟨C,hc,?_⟩
  filter_upwards [P.capacity good,P.rank_margin good B] with H e t
  obtain ⟨h,i,o,_⟩ := e
  obtain ⟨X,Y,K,E,eq,r,b⟩ := f H h i.le o.le
  exact ⟨h,X,Y,K,E,eq,r.trans_lt t,b⟩

end Plan

end Rect
end Chirp
#print axioms Chirp.Rect.Plan.rank_limit
#print axioms Chirp.Rect.Plan.rank_margin
#print axioms Chirp.Rect.Plan.tight
