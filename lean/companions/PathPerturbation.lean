import PathCoordinates

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast

variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [FiniteDimensional ℂ X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  [FiniteDimensional ℂ Y]

lemma move (A B : X →ₗ[ℂ] Y) {δ : ℝ} (h : 0 ≤ δ) (e : ∀ x, ‖A x-B x‖ ≤ δ * ‖x‖)
    (i : ℕ) : A.singularValues i ≤ B.singularValues i + δ := by
  have t := B.singularValues_nonneg i
  have m := interlace A B (0 : X →ₗ[ℂ] Y) t h (fun x _ => e x)
  rw [LinearMap.range_zero,finrank_bot,add_zero] at m
  by_contra! lt
  have u := (gt_iff A (add_nonneg t h)).mp lt
  exact (lt_irrefl _ : ¬ B.singularValues i < B.singularValues i)
    ((gt_iff B t).mpr (u.trans_le m))

theorem perturbation (A B : X →ₗ[ℂ] Y) {δ : ℝ} (h : 0 ≤ δ)
    (e : ∀ x, ‖A x-B x‖ ≤ δ * ‖x‖) (i : ℕ) :
    |A.singularValues i-B.singularValues i| ≤ δ := by
  have l := move A B h e i
  have r := move B A h (fun x => by rw [norm_sub_rev]; exact e x) i
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem return_change (I O : Finset ℤ) (k : ℕ) (g d z : ℂ) (i : ℕ) :
    |(rectanglePath I O k g d z).singularValues i -
      (rectanglePath I O k g d 0).singularValues i| ≤ ‖z‖ := by
  apply perturbation _ _ (norm_nonneg _)
  intro x
  simp only [rectanglePath,zero_smul,add_zero,LinearMap.add_apply,add_sub_cancel_left,
    LinearMap.smul_apply,norm_smul]
  exact mul_le_mul_of_nonneg_left (step_bound _ _ _ _) (norm_nonneg _)

end Paths
end Chirp
#print axioms Chirp.Paths.perturbation
#print axioms Chirp.Paths.return_change
