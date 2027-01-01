import MaskCancellation

open MeasureTheory Set Filter Topology Module
open scoped ContDiff Classical
noncomputable section
namespace Chirp
namespace Correction
open Expansion Rect Paths Counts
namespace Design
variable {α b δ ν η v l u : ℝ} {k H : ℕ} (D : Design α k b δ)

/-- Charge the last direction unless both tests permit cancellation.
Where the critical length has zero mass the test is immaterial. -/
def keep (v : ℝ) : ℝ := if v ∈ D.core then Counts.test α k (b-2*δ) v else 1

def cost := ∫ v in Ioo (0:ℝ) 1, densityAt α k D.keep v

lemma core_closed : IsClosed D.core :=
  isClosed_Icc.inter (isClosed_Iic.union isClosed_Ici)

lemma keep_unit (v : ℝ) : D.keep v ∈ Icc (0:ℝ) 1 := by
  unfold keep Counts.test
  split_ifs <;> simp

lemma keep_norm (v : ℝ) : ‖D.keep v‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (D.keep_unit v).1]
  exact (D.keep_unit v).2

lemma keep_measurable : Measurable D.keep :=
  (measurable_const.ite (test_measurable α k (b-2*δ)) measurable_const).ite
    D.core_closed.measurableSet measurable_const

/-- Besides threshold ties, only four possible strip endpoints need
to be excluded in the Riemann test. Individual grid nodes remain. -/
theorem keep_test {I : Seg} (h : I.pts ⊆ Ioo (0:ℝ) 1) : I.Test D.keep := by
  refine ⟨⟨1,zero_le_one,fun x _ => D.keep_norm x⟩,?_⟩
  have avoid (a : ℝ) : ∀ᵐ x ∂volume.restrict I.pts, x ≠ a :=
    ae_restrict_of_ae (by simp [ae_iff])
  filter_upwards [((strict_rule α k D.inner_pos).regular h).regular,
    avoid (leftEdge α k + 2*D.w),avoid (rightEdge α k - 2*D.w),
    avoid (α-2*D.w),avoid (α+2*D.w)] with x t p q a d
  by_cases m : x ∈ D.core
  · have n : D.core ∈ 𝓝 x := by
      have s := Icc_mem_nhds (lt_of_le_of_ne m.1.1 p.symm) (lt_of_le_of_ne m.1.2 q)
      apply inter_mem s
      rcases m.2 with l|r
      · exact mem_of_superset (Iic_mem_nhds (lt_of_le_of_ne l a)) subset_union_left
      exact mem_of_superset (Ici_mem_nhds (lt_of_le_of_ne r d.symm)) subset_union_right
    exact t.congr_of_eventuallyEq
      (eventually_of_mem (mem_nhdsWithin_of_mem_nhds n) fun _ y => if_pos y) (if_pos m)
  have n := D.core_closed.isOpen_compl.mem_nhds m
  exact (continuousWithinAt_const (b := (1:ℝ))).congr_of_eventuallyEq
    (eventually_of_mem (mem_nhdsWithin_of_mem_nhds n) fun _ y => if_neg y) (if_neg m)

theorem rule : Rule α k D.keep D.cost := by
  have c := (const_int 0 1 1).mono_set Ioo_subset_Ico_self
  have m := D.keep_measurable.aestronglyMeasurable (μ := volume.restrict (Ioo 0 1))
  have u := Eventually.of_forall (f := ae (volume.restrict (Ioo 0 1))) D.keep_norm
  refine ⟨D.keep_unit,Integrable.mono' c m u,fun h => D.keep_test h,⟨?_,rfl⟩⟩
  have r := Integrable.bdd_mul (layer_int α k) m u
  simp_rw [mul_comm (D.keep _)] at r
  exact (c.sub (tail_int α k)).add r

end Design
end Correction
end Chirp
#print axioms Chirp.Correction.Design.keep_test
#print axioms Chirp.Correction.Design.rule
