import ShapeCenter
import ShapeBounds

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Shape

open Schedule

variable {j : ℕ} {q : ℝ}

lemma portion_pos (hj : 2 ≤ j) (hq : q ∈ Ioo (0:ℝ) 1) :
    0 ≤ portion id (j-1) q := by
  rw [portion_eq (by omega) hq.1.le]
  exact le_max_right _ _

lemma centered_part_le (hj : 2 ≤ j) (hq : q ∈ Ioo (0:ℝ) 1) :
    |leftPart j q - leftShare j * portion id (j-1) q| ≤ portion id (j-1) q := by
  have p := portion_pos hj hq
  obtain ⟨l,r⟩ := leftShare_mem hj
  have v := mul_nonneg l p
  have w := mul_le_of_le_one_left p r
  rw [leftPart,abs_le]
  split <;> constructor <;> linarith

lemma near_center (hj : 2 ≤ j) (hq : q ∈ Ioo (0:ℝ) 1) (h : portion id (j-1) q ≠ 0) :
    |q - 1/j| ≤ 2/(j:ℝ)^2 := by
  have p : (0:ℝ) < j := Nat.cast_pos.mpr (by omega)
  have x := supported (by omega) hq.1 h
  have e := point_le hj x
  rw [point_inverse] at e
  change q ≤ 2/j at e
  rw [portion_eq (by omega) hq.1.le,id_eq] at h
  have u : |j*q - 1| < q :=
    lt_of_not_ge fun r => h (max_eq_right (sub_nonpos.mpr r))
  rw [show q - 1/j = (j*q-1)/j by field_simp,abs_div,abs_of_pos p,sq,← div_div]
  exact div_le_div_of_nonneg_right (u.le.trans e) p.le

namespace Sweep
variable (S : Sweep)

lemma weighted_integrable (j : ℕ) :
    IntegrableOn (fun q => deriv S.p q * portion id (j-1) q) (Ioo 0 1) :=
  ((show ContinuousOn (deriv S.p) (Icc 0 1) from fun _ hu =>
    (S.velocity hu).continuousAt.continuousWithinAt).mul
      (by unfold portion lengthAt; fun_prop : ContinuousOn (portion id (j-1)) (Icc 0 1))
    ).integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem minimum_density :
    ∃ m : ℝ, 0 < m ∧ ∀ q ∈ Icc (0:ℝ) 1, m ≤ deriv S.p q := by
  have c : ContinuousOn (deriv S.p) (Icc 0 1) :=
    fun _ hu => (S.velocity hu).continuousAt.continuousWithinAt
  obtain ⟨u,hu,h⟩ := isCompact_Icc.exists_isMinOn ⟨0,left⟩ c
  exact ⟨_,S.rising _ hu,fun _ hq => h hq⟩

theorem jump_pos (hj : 2 ≤ j) : 0 < S.jump j := by
  obtain ⟨m,hm,r⟩ := S.minimum_density
  rw [S.jump_integral hj]
  have h : (2:ℝ) ≤ j := by exact_mod_cast hj
  have a : 0 < (j:ℝ)^2-1 := by nlinarith
  have p : (0:ℝ) < j := by linarith
  have w := (portion_integrable j).const_mul m
  apply lt_of_lt_of_le _ (setIntegral_mono_on w (S.weighted_integrable j) measurableSet_Ioo
    (fun q hq => mul_le_mul_of_nonneg_right (r _ (Ioo_subset_Icc_self hq)) (portion_pos hj hq)))
  rw [integral_const_mul,(unit_areas hj).2]
  positivity

end Sweep

end Shape
end Chirp
#print axioms Chirp.Shape.centered_part_le
#print axioms Chirp.Shape.near_center
#print axioms Chirp.Shape.Sweep.minimum_density
#print axioms Chirp.Shape.Sweep.jump_pos
