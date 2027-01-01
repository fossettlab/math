import MaskTest

open MeasureTheory Set Filter Topology Module
open scoped ContDiff Classical
noncomputable section
namespace Chirp
namespace Correction
open Expansion Rect Paths Counts
variable {α b δ ν η v l u : ℝ} {k H : ℕ}

lemma layer_bounds (ha : 0 < α) (hv : v ∈ Ioo (0:ℝ) 1) (k : ℕ) :
    layer α k v ∈ Icc (0:ℝ) 1 := by
  have h : 0 ≤ min (v/α) 1 := le_min (div_pos hv.1 ha).le zero_le_one
  unfold layer Chirp.tail
  constructor
  · apply sub_nonneg.mpr
    apply min_le_min le_rfl
    apply max_le_max _ le_rfl
    push_cast
    linarith
  exact sub_le_self _ (le_min h (le_max_right _ _)) |>.trans
    ((min_le_left _ _).trans (min_le_right _ _))

namespace Design
variable {α b δ ν η v l u : ℝ} {k H : ℕ} (D : Design α k b δ)

/-- Only the mass of the critical length is charged on the strips. -/
theorem density_bounds (hv : v ∈ Ioo (0:ℝ) 1) :
    densityAt α k (test α k (b-2*δ)) v ≤ densityAt α k D.keep v ∧
    densityAt α k D.keep v ≤ densityAt α k (test α k (b-2*δ)) v +
      D.strips.indicator (fun _ => (1:ℝ)) v := by
  have h := layer_bounds D.pos hv k
  have t := (strict_rule α k D.inner_pos).unit v
  have r := indicator_nonneg (s := D.strips) (fun _ _ => zero_le_one (α := ℝ)) v
  simp only [densityAt,keep]
  split
  · exact ⟨le_rfl,le_add_of_nonneg_right r⟩
  rename_i m
  refine ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_left t.2 h.1),?_⟩
  rcases h.1.eq_or_lt with e|p
  · rw [← e,zero_mul,zero_mul]
    exact le_add_of_nonneg_right r
  rw [indicator_of_mem (D.exceptional hv p m),mul_one]
  linarith [mul_nonneg h.1 t.1,h.2]

theorem cost_bounds :
    curve α k (b-2*δ) ≤ D.cost ∧ D.cost ≤ curve α k (b-2*δ) + 8*D.w := by
  have m := D.strips_compact.measurableSet
  have i := ((const_int 0 1 1).mono_set Ioo_subset_Ico_self).indicator m
  have h := integrated_bounds (density_integral α k (b-2*δ)).1 D.rule.total.1 i
    (fun _ hv => D.density_bounds hv)
  rw [(density_integral α k (b-2*δ)).2,D.rule.total.2,
    setIntegral_indicator m,setIntegral_const,smul_eq_mul,mul_one] at h
  exact ⟨h.1,h.2.trans (add_le_add le_rfl
    ((measureReal_mono inter_subset_right D.strips_compact.measure_lt_top.ne).trans
      D.strips_volume))⟩

end Design
end Correction
end Chirp
#print axioms Chirp.Correction.Design.density_bounds
#print axioms Chirp.Correction.Design.cost_bounds
#print axioms Chirp.Correction.layer_bounds
