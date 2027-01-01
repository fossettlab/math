import CountTiles

open Module MeasureTheory Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Counts
open Forecast Rect Expansion Paths
variable {α b L η : ℝ} {k H : ℕ} (P : Plan α k) {g : ℝ → ℝ} {v y : ℝ} {r : Tile}

/-- Integrate along the time coordinate first. Disjointness is used for
the pointwise comparison in retained_eq, not for the finite sum here. -/
theorem retained_slice (g : ℝ → ℝ) (v : ℝ) :
    IntegrableOn (retained P g v) (Ioo 0 (speedAt α v)) ∧
      (∫ y in Ioo 0 (speedAt α v), retained P g v y) = retainedAt P g v := by
  have hi (r : Tile) (_ : r ∈ P.tiles) :
      Integrable (strip P g r v) (volume.restrict (Ioo 0 (speedAt α v))) := by
    unfold strip
    split
    · exact ((const_int _ _ _).mono_set Ioo_subset_Ico_self).indicator measurableSet_Ico
    exact integrable_zero _ _ _
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold retained retainedAt
  rw [integral_finsetSum _ hi]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases h : v ∈ (P.part r.1).pts
  · have sub : (P.base r.2).pts ⊆ Ioo 0 (speedAt α v) :=
      fun y hy => (P.rectangle hr (v := v) (y := y) ⟨h,hy⟩).2.1
    obtain ⟨j,i⟩ := P.tile_mem hr
    have t := P.base_fits j i
    rw [strip,if_pos h,indicator_of_mem h,setIntegral_indicator
      (show MeasurableSet (P.base r.2).pts from measurableSet_Ico),
      inter_eq_self_of_subset_right sub,setIntegral_const,Seg.pts,Real.volume_real_Ico,
      max_eq_left (sub_nonneg.mpr t.2.1.le),smul_eq_mul]
    rfl
  simp [strip,h]

theorem retained_integral (u : Rule α k g L) :
    IntegrableOn (retainedAt P g) (Ioo 0 1) ∧
      (∫ v in Ioo (0:ℝ) 1, retainedAt P g v) = retainedMass P g := by
  let f (r : Tile) := (P.part r.1).pts.indicator
    (fun v => (P.base r.2).len * tileScore α k g r v)
  have hi (r : Tile) (_ : r ∈ P.tiles) :
      Integrable (f r) (volume.restrict (Ioo 0 1)) :=
    ((u.score_int (tileDepth α r)).const_mul _).indicator measurableSet_Ico
  refine ⟨integrable_finsetSum _ hi,?_⟩
  change (∫ v in Ioo (0:ℝ) 1, ∑ r ∈ P.tiles, f r v) = _
  rw [integral_finsetSum _ hi,retainedMass]
  apply Finset.sum_congr rfl
  intro r hr
  unfold f
  rw [setIntegral_indicator
    (show MeasurableSet (P.part r.1).pts from measurableSet_Ico),
    inter_eq_self_of_subset_right (part_inside P hr),integral_const_mul]

end Counts
end Chirp
#print axioms Chirp.Counts.retained_slice
#print axioms Chirp.Counts.retained_integral
