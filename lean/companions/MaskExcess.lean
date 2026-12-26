import MaskCost

open MeasureTheory Set Filter Topology Module
open scoped ContDiff Classical
noncomputable section
namespace Chirp
namespace Correction
open Expansion Rect Paths Counts
namespace Design
variable {α b δ ν η v l u : ℝ} {k H : ℕ} (D : Design α k b δ)

/-- Outside the flat part of the spatial cutoff, only frequencies below
or at the inner threshold can incur an extra charge. -/
theorem cost_exact :
    D.cost = curve α k (b-2*δ) +
      ∫ v in {v ∈ Ioo (0:ℝ) 1 | v ∉ D.core ∧ W α k v ≤ b-2*δ}, layer α k v := by
  let S := D.coreᶜ ∩ {v | contributes α k (b-2*δ) v}ᶜ
  have m : MeasurableSet S :=
    D.core_closed.measurableSet.compl.inter (test_measurable α k (b-2*δ)).compl
  have e : Ioo (0:ℝ) 1 ∩ S = {v ∈ Ioo (0:ℝ) 1 | v ∉ D.core ∧ W α k v ≤ b-2*δ} := by
    ext v
    by_cases t : v ∈ Ioo (0:ℝ) 1
    · simp only [S,mem_inter_iff,mem_compl_iff,mem_setOf_eq,← test_weight t α (b-2*δ) k,not_lt]
    simp only [mem_inter_iff,mem_setOf_eq,t,false_and]
  have i := density_integral α k (b-2*δ)
  have s : IntegrableOn (S.indicator (layer α k)) (Ioo 0 1) := (layer_int α k).indicator m
  rw [cost,← e,← setIntegral_indicator m,← i.2,← integral_add i.1 s]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v _
  by_cases a : v ∈ D.core
  · simp [densityAt,keep,a,indicator_of_notMem (show v ∉ S from fun p => p.1 a)]
  by_cases h : contributes α k (b-2*δ) v
  · simp [densityAt,keep,test,a,h,indicator_of_notMem (show v ∉ S from fun p => p.2 h)]
  simp [densityAt,keep,test,a,h,indicator_of_mem (show v ∈ S from ⟨a,h⟩)]

end Design
end Correction
end Chirp
#print axioms Chirp.Correction.Design.cost_exact
