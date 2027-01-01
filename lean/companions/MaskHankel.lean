import MaskRanks
import HankelCount

open MeasureTheory Set Filter Topology Module
open scoped ContDiff Classical
noncomputable section
namespace Chirp
namespace Correction
open Expansion Rect Paths Counts
variable {α b δ ν η v l u : ℝ} {k H : ℕ}

/-- The reversal in the sampled cut just permutes the output coordinates.
Here the Hankel matrix has side 2H since the correction can occupy lag 2H. -/
theorem sampled_norm (H : ℕ) (h : ℕ → ℂ) (x : Window H) :
    ‖sampled H h x‖ = ‖hankel (2*H) h x‖ := by
  have r (i : Fin (2*H)) : sampled H h x i = hankel (2*H) h x i.rev := by
    simp only [sampled,hankel,Matrix.toEuclideanLin,Matrix.toLpLin_apply,Matrix.mulVec,
      dotProduct,Matrix.of_apply]
  suffices e : ‖sampled H h x‖^2 = ‖hankel (2*H) h x‖^2 by
    nlinarith [norm_nonneg (sampled H h x),norm_nonneg (hankel (2*H) h x)]
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  simp_rw [r]
  exact Equiv.sum_comp Fin.revPerm (fun i => ‖hankel (2*H) h x i‖^2)

theorem hankel_bound {h : ℕ → ℂ} {F : Window H →ₗ[ℂ] Window H} {t : ℝ}
    (e : ‖(sampled H h-F).toContinuousLinearMap‖ ≤ t) :
    (hankel (2*H) h).singularValues (finrank ℂ F.range) ≤ t := by
  have p : 0 ≤ t := (norm_nonneg _).trans e
  refine Paths.upper (X := Window H) (Y := Window H) (Z := ↥F.range)
    (hankel (2*H) h) F.rangeRestrict le_rfl p ?_
  intro x hx
  have z : F x = 0 := congrArg Subtype.val hx
  have u := ((sampled H h-F).toContinuousLinearMap.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right e (norm_nonneg _))
  change ‖sampled H h x - F x‖ ≤ _ at u
  rwa [z,sub_zero,sampled_norm] at u

namespace Design
variable {α b δ ν η v l u : ℝ} {k H : ℕ} (D : Design α k b δ)

/-- With both allowances fixed first, the Hankel approximation and its
singular-value certificate hold at the same rank. -/
theorem hankel_rank (hn : 8*D.w < ν) (he : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℕ in atTop, ∃ n : ℕ,
      (n:ℝ)/H < curve α k (b-2*δ) + ν + η ∧
      (hankel (2*H) (correctedTap α k D.c H)).singularValues n ≤ C*eps H^(k+2) ∧
      ∃ B : Window H →ₗ[ℂ] Window H, finrank ℂ B.range ≤ n ∧
        ‖(hankel (2*H) (correctedTap α k D.c H)-B).toContinuousLinearMap‖ ≤ C*eps H^(k+2) := by
  obtain ⟨P,g⟩ := plan_exists D.pos D.sweep k he
  obtain ⟨C,hc,e⟩ := D.physical_rank P g hn
  refine ⟨C,hc,?_⟩
  filter_upwards [e,eventually_gt_atTop (0:ℕ)] with H a h
  obtain ⟨F,r,f⟩ := a
  have u := hankel_bound f
  exact ⟨finrank ℂ F.range,(div_lt_iff₀ (by positivity : (0:ℝ) < H)).mpr r,u,approximation _ u⟩

end Design
end Correction
end Chirp
#print axioms Chirp.Correction.Design.hankel_rank
#print axioms Chirp.Correction.sampled_norm
#print axioms Chirp.Correction.hankel_bound
