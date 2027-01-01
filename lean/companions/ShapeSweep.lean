import ShapeTent
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Shape

/-- p is the instantaneous frequency f'. The shape theorem only uses
two continuous derivatives of p and one of the complex amplitude. -/
structure Sweep where
  p : ℝ → ℝ
  a : ℝ → ℂ
  zero : p 0 = 0
  band : p 1 < 1
  regular : ∀ q ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 p q
  rising : ∀ q ∈ Icc (0:ℝ) 1, 0 < deriv p q
  smooth : ∀ q ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 a q
  nonzero : ∀ q ∈ Icc (0:ℝ) 1, a q ≠ 0

namespace Sweep

variable (S : Sweep) {u v : ℝ}

lemma velocity (hu : u ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 1 (deriv S.p) u :=
  (S.regular u hu).derivWithin le_rfl

lemma slope (hu : u ∈ Icc (0:ℝ) 1) : HasDerivAt S.p (deriv S.p u) u :=
  ((S.regular u hu).differentiableAt (by norm_num)).hasDerivAt

lemma continuous : ContinuousOn S.p (Icc 0 1) :=
  fun _ h => (S.slope h).continuousAt.continuousWithinAt

theorem increasing : StrictMonoOn S.p (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) S.continuous fun u h =>
    S.rising u (interior_subset h)

lemma left : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
lemma right : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one

lemma active (hu : u ∈ Ioo (0:ℝ) 1) : S.p u ∈ Ioo (0:ℝ) (S.p 1) := by
  have c := Ioo_subset_Icc_self hu
  exact ⟨S.zero ▸ S.increasing left c hu.1,S.increasing c right hu.2⟩

lemma inside (hu : u ∈ Ioo (0:ℝ) 1) : S.p u ∈ Ioo (0:ℝ) 1 :=
  Ioo_subset_Ioo le_rfl S.band.le (S.active hu)

theorem active_image : S.p '' Ioo 0 1 = Ioo 0 (S.p 1) := by
  refine Subset.antisymm ?_ ?_
  · rintro v ⟨u,hu,rfl⟩
    exact S.active hu
  simpa only [S.zero] using intermediate_value_Ioo zero_le_one S.continuous

/-- The inverse delay on the active band, extended by 1 elsewhere. -/
def delay (v : ℝ) :=
  if v ∈ Ioo (0:ℝ) (S.p 1) then Function.invFunOn S.p (Ioo 0 1) v else 1

theorem delay_p (hu : u ∈ Ioo (0:ℝ) 1) : S.delay (S.p u) = u := by
  rw [delay,if_pos (S.active hu)]
  exact (S.increasing.injOn.mono Ioo_subset_Icc_self).leftInvOn_invFunOn hu

lemma delay_active (hv : v ∈ Ioo (0:ℝ) (S.p 1)) :
    S.delay v ∈ Ioo (0:ℝ) 1 ∧ S.p (S.delay v) = v := by
  rw [delay,if_pos hv]
  exact Function.invFunOn_pos (S.active_image.symm ▸ hv : v ∈ S.p '' Ioo 0 1)

lemma delay_range (v : ℝ) : 0 < S.delay v ∧ S.delay v ≤ 1 := by
  by_cases hv : v ∈ Ioo (0:ℝ) (S.p 1)
  · exact ⟨(S.delay_active hv).1.1,(S.delay_active hv).1.2.le⟩
  rw [delay,if_neg hv]
  exact ⟨zero_lt_one,le_rfl⟩

theorem measurable_delay : Measurable S.delay := by
  have m : Monotone (fun v : Ioo (0:ℝ) (S.p 1) => Function.invFunOn S.p (Ioo 0 1) v) := by
    intro v w h
    obtain ⟨x,a⟩ := S.delay_active v.property
    obtain ⟨y,b⟩ := S.delay_active w.property
    have l := (S.increasing.le_iff_le (Ioo_subset_Icc_self x) (Ioo_subset_Icc_self y)).mp
      (a.trans_le ((show v.val ≤ w.val from h).trans_eq b.symm))
    simpa only [delay,if_pos v.property,if_pos w.property] using l
  exact m.measurable.dite (measurable_const (a := (1:ℝ))) measurableSet_Ioo

lemma delay_small (hv : S.delay v < 1) :
    S.delay v ∈ Ioo (0:ℝ) 1 ∧ S.p (S.delay v) = v := by
  by_cases h : v ∈ Ioo (0:ℝ) (S.p 1)
  · exact S.delay_active h
  simp [delay,h] at hv

end Sweep

end Shape
end Chirp
#print axioms Chirp.Shape.Sweep.increasing
#print axioms Chirp.Shape.Sweep.active_image
#print axioms Chirp.Shape.Sweep.delay_p
#print axioms Chirp.Shape.Sweep.measurable_delay
