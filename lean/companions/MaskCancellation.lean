import MaskCorrection

open MeasureTheory Set Filter Topology Module
open scoped ContDiff Classical
noncomputable section
namespace Chirp
namespace Correction
open Expansion Rect Paths Counts
namespace Design
variable {α b δ ν η v l u : ℝ} {k H : ℕ} (D : Design α k b δ)

include D in
lemma inner_pos : 0 < b-2*δ := sub_pos.mpr D.level

lemma fraction_range (v : ℝ) : D.fraction v ∈ Icc (0:ℝ) 1 :=
  unit_mul (D.zeta_range v) (theta_range _ _ D.margin)

theorem fraction_one :
    D.fraction v = 1 ↔ v ∈ D.core ∧ W α k v ≤ b-2*δ := by
  rw [fraction,unit_eq (D.zeta_range _) (theta_range _ _ D.margin),D.zeta_one,
    theta_one D.margin]

theorem residual (v : ℝ) :
    criticalTerm α v k (D.c v) = (1 - (D.fraction v:ℂ)) * Paths.coefficient α k v := by
  rw [criticalTerm,c]
  ring

theorem cancels (m : v ∈ D.core) (h : W α k v ≤ b-2*δ) :
    criticalTerm α v k (D.c v) = 0 := by
  rw [D.residual,D.fraction_one.mpr ⟨m,h⟩,Complex.ofReal_one,sub_self,zero_mul]

include D in
lemma coefficient_ne (hv : v ∈ Ioo (0:ℝ) 1) (act : 0 < k → v < α) :
    Paths.coefficient α k v ≠ 0 := norm_pos_iff.mp (by
  rw [coefficient_norm D.pos hv act,W]
  exact div_pos (by rw [peak_sqrt D.pos]; exact pow_pos (Real.sqrt_pos.mpr D.pos) _) (wave_pos _ hv))

/-- On every path of the critical length the only zero residuals are
the intended cancellations. Equality at the inner threshold is included. -/
theorem cancel_iff (hv : v ∈ Ioo (0:ℝ) 1) (act : 0 < k → v < α) :
    criticalTerm α v k (D.c v) = 0 ↔ v ∈ D.core ∧ W α k v ≤ b-2*δ := by
  rw [D.residual,mul_eq_zero,or_iff_left (D.coefficient_ne hv act),sub_eq_zero,eq_comm,
    Complex.ofReal_eq_one,D.fraction_one]

theorem large_off (h : b-δ ≤ W α k v) : D.c v = 0 := by
  simp [c,fraction,(theta_zero D.margin).mpr h]

theorem budget (v : ℝ) : ‖D.c v‖ ≤ b-δ := by
  have t : 0 ≤ b-δ := by linarith [D.margin,D.level]
  by_cases m : v ∈ D.safe
  · obtain ⟨hv,_,_,a⟩ := D.safe_spec m
    rcases le_or_gt (b-δ) (W α k v) with h|h
    · rwa [D.large_off h,norm_zero]
    rw [c,norm_mul,norm_neg,Complex.norm_of_nonneg (D.fraction_range v).1,
      coefficient_norm D.pos hv a]
    exact (mul_le_of_le_one_left (by rw [← coefficient_norm D.pos hv a]; positivity)
      (D.fraction_range v).2).trans h.le
  rwa [D.c_off m,norm_zero]

theorem support_spec (h : v ∈ tsupport D.c) :
    v ∈ Ioo (0:ℝ) 1 ∧ v ≠ α ∧ 0 < layer α k v ∧ W α k v ≤ b-δ := by
  obtain ⟨m,e,f,_⟩ := D.safe_spec (D.support h)
  refine ⟨m,e,f,?_⟩
  by_contra! z
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) h
  filter_upwards [(weight_smooth α k m).continuousAt.eventually (lt_mem_nhds z)] with x hx
  exact D.large_off hx.le

end Design
end Correction
end Chirp
#print axioms Chirp.Correction.Design.fraction_one
#print axioms Chirp.Correction.Design.residual
#print axioms Chirp.Correction.Design.cancels
#print axioms Chirp.Correction.Design.cancel_iff
#print axioms Chirp.Correction.Design.budget
#print axioms Chirp.Correction.Design.support_spec
