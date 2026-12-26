import PolarAssembly
import GlobalGram
import GlobalColumns

open MeasureTheory Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
open Expansion

namespace Plan
variable {α η : ℝ} {k : ℕ} (P : Plan α k) {w : ℝ} {a : ℤ} {H p : ℕ}
  {l u : ℝ} {c : ℝ → ℂ}

/-- A.4 before discarding the return tail. The rank and gain constants
do not depend on H. The two dimension tests are the only size conditions
besides having positive sample lengths. -/
theorem full_assembly (R : ReturnBand α k c l u) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ H : ℕ, P.Ready H →
      P.columns 0 H ≤ 2*H → P.columns (-1) H ≤ 2*H →
      ∃ (X : P.Space H 0 →ₗᵢ[ℂ] Window H) (Y : P.Space H (-1) →ₗᵢ[ℂ] Window H)
        (K E : Window H →ₗ[ℂ] Window H),
        P.fullCut c H = embedded X Y (P.paths H c) + K + E ∧
        (finrank ℂ K.range:ℝ) ≤ 2*(H:ℝ) - P.columns 0 H + B * Real.sqrt H ∧
        ∀ x, ‖E x‖ ≤ C/(H:ℝ)^(k+2) * ‖x‖ := by
  obtain ⟨a,ha,ba⟩ := P.fullCut_bound R
  obtain ⟨b,hb,bm⟩ := P.paths_bound R
  obtain ⟨g,gp⟩ := P.global_gram (.inl rfl : edge 0) (Nat.succ_pos (k+2))
  obtain ⟨f,gq⟩ := P.global_gram (.inr rfl : edge (-1)) (by omega : 0 < k+2)
  obtain ⟨d,bd⟩ := P.global_columns R
  refine ⟨2*|d+g+f|,|d+a*g+f*b|,by positivity,abs_nonneg _,?_⟩
  intro H h i o
  have dim : finrank ℂ (Window H) = 2*H := by simp [Window]
  have hi : finrank ℂ (P.Space H 0) ≤ finrank ℂ (Window H) := by
    rw [P.dimension,dim]; exact i
  have ho : finrank ℂ (P.Space H (-1)) ≤ finrank ℂ (Window H) := by
    rw [P.dimension,dim]; exact o
  obtain ⟨X,Y,K,E,eq,r,e⟩ := polar_assembly (P.fullCut c H) (P.paths H c)
    (P.synthesis h 0) (P.synthesis h (-1)) h.1 hi ho ha hb (ba H h.1) (bm H h)
    (gp H h) (gq H h) (bd H h)
  refine ⟨X,Y,K,E,eq,?_,fun x => (e x).trans ?_⟩
  · rw [P.dimension,dim,Nat.cast_mul,Nat.cast_ofNat] at r
    have t : 1 ≤ Real.sqrt H := Real.one_le_sqrt.mpr
      (by exact_mod_cast (show 1 ≤ H from h.1))
    apply r.trans
    apply add_le_add le_rfl
    calc
      _ ≤ |d+g+f| * (2 * Real.sqrt H) :=
        mul_le_mul (le_abs_self _) (by linarith) (by positivity) (abs_nonneg _)
      _ = _ := by ring
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)) (norm_nonneg _)

/-- The actual reversed, padded Hankel cut. Only the small operator
changes when the forbidden physical lags of the return are discarded. -/
theorem physical_assembly (R : ReturnBand α k c l u) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ H : ℕ, P.Ready H →
      P.columns 0 H ≤ 2*H → P.columns (-1) H ≤ 2*H →
      ∃ (X : P.Space H 0 →ₗᵢ[ℂ] Window H) (Y : P.Space H (-1) →ₗᵢ[ℂ] Window H)
        (K E : Window H →ₗ[ℂ] Window H),
        sampled H (correctedTap α k c H) = embedded X Y (P.paths H c) + K + E ∧
        (finrank ℂ K.range:ℝ) ≤ 2*(H:ℝ) - P.columns 0 H + B * Real.sqrt H ∧
        ‖E.toContinuousLinearMap‖ ≤ C/(H:ℝ)^(k+2) := by
  obtain ⟨B,C,hb,hc,f⟩ := P.full_assembly R
  obtain ⟨D,hd,g⟩ := R.corrected_compression P.G.hr (k+2)
  refine ⟨B,C+D,hb,add_nonneg hc hd,?_⟩
  intro H h i o
  obtain ⟨X,Y,K,E,eq,r,e⟩ := f H h i o
  let T := P.fullCut c H - sampled H (correctedTap α k c H)
  refine ⟨X,Y,K,E-T,?_,r,?_⟩
  · unfold T
    rw [eq]
    abel
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖E x - T x‖ ≤ _
  rw [add_div,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (e x) (g H h.1 x))

end Plan

end Rect
end Chirp
#print axioms Chirp.Rect.Plan.full_assembly
#print axioms Chirp.Rect.Plan.physical_assembly
