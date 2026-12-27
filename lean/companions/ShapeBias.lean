import ShapeVariation

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Shape

open Schedule
namespace Sweep
variable (S : Sweep)

variable {j : ℕ}

lemma left_integrable (j : ℕ) :
    IntegrableOn (fun q => deriv S.p q * leftPart j q) (Ioo 0 1) := by
  have h := (S.weighted_integrable j).indicator (measurableSet_Iio (a := 1/(j:ℝ)))
  rw [show (fun q => deriv S.p q * leftPart j q) =
    (Iio (1/(j:ℝ))).indicator (fun q => deriv S.p q * portion id (j-1) q) by
      funext q
      simp only [leftPart,mul_ite,mul_zero,Set.indicator,mem_Iio]]
  exact h

/-- Subtract the density at the center from both integrands.
Its contribution cancels by the exact constant-density area. -/
lemma center_difference (hj : 2 ≤ j) (c : ℝ) :
    (∫ q in Ioo (0:ℝ) 1, deriv S.p q * leftPart j q) - S.jump j * leftShare j =
    ∫ q in Ioo (0:ℝ) 1, (deriv S.p q - c) * (leftPart j q - leftShare j * portion id (j-1) q) := by
  have h : (∫ q in Ioo (0:ℝ) 1, c * leftPart j q) -
      ∫ q in Ioo (0:ℝ) 1, c * leftShare j * portion id (j-1) q = 0 := by
    rw [integral_const_mul,integral_const_mul,leftPart_area hj,mul_assoc,sub_self]
  have cancel (a : ℝ) : a = a - ((∫ q in Ioo (0:ℝ) 1, c * leftPart j q) -
      ∫ q in Ioo (0:ℝ) 1, c * leftShare j * portion id (j-1) q) := by rw [h,sub_zero]
  rw [S.jump_integral hj,← integral_mul_const,cancel
    ((∫ q in Ioo (0:ℝ) 1, deriv S.p q * leftPart j q) - _),
    ← integral_sub' (S.left_integrable j) ((S.weighted_integrable j).mul_const _),
    ← integral_sub' ((leftPart_integrable j).const_mul _) ((portion_integrable j).const_mul _),
    ← integral_sub ((S.left_integrable j).sub ((S.weighted_integrable j).mul_const _))
      (((leftPart_integrable j).const_mul _).sub ((portion_integrable j).const_mul _))]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro q _
  simp only [Pi.sub_apply]
  ring

/-- All admissible data have the same first correction at the center. -/
theorem center_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop, |S.fraction j 0 - leftShare j| ≤ C/(j:ℝ)^2 := by
  obtain ⟨m,hm,b⟩ := S.minimum_density
  obtain ⟨K,hk,_,lip⟩ := bounded_slope (fun _ hu => S.velocity hu)
  refine ⟨2*K/m,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2,S.eventual_center] with j hj h
  have p := S.jump_pos hj
  have t : (0:ℝ) < j := Nat.cast_pos.mpr (by omega)
  rw [h,div_sub' p.ne',abs_div,abs_of_pos p,div_le_iff₀ p,
    S.center_difference hj (deriv S.p (1/j)),S.jump_integral hj,← integral_const_mul]
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((S.weighted_integrable j).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
  rw [Real.norm_eq_abs,abs_mul]
  apply (mul_le_mul_of_nonneg_left (centered_part_le hj hq) (abs_nonneg _)).trans
  by_cases z : portion id (j-1) q = 0
  · simp [z]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (portion_pos hj hq)
  have i := Ioo_subset_Icc_self hq
  calc
    _ ≤ K * |q - 1/j| := lip _ (Ioo_subset_Icc_self (center_mem hj)) _ i
    _ ≤ K * (2/(j:ℝ)^2) := mul_le_mul_of_nonneg_left (near_center hj hq z) hk.le
    _ = 2*K/m/(j:ℝ)^2 * m := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (b q i) (by positivity)

/-- The order 1/j of the uniform error cannot be improved, even at s=0. -/
theorem center_bias :
    Tendsto (fun j : ℕ => j * (1/2 - S.fraction j 0)) atTop (𝓝 (1/2)) := by
  obtain ⟨C,_,b⟩ := S.center_rate
  rw [← tendsto_sub_nhds_zero_iff,tendsto_zero_iff_abs_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun _ => abs_nonneg _)
  filter_upwards [eventually_gt_atTop 0,b] with j hj h
  have p : (0:ℝ) < j := by exact_mod_cast hj
  change |j * (1/2 - S.fraction j 0) - 1/2| ≤ C/j
  rw [show j * (1/2 - S.fraction j 0) - 1/2 =
      (j:ℝ) * (leftShare j - S.fraction j 0) by unfold leftShare; field_simp; ring,
    abs_mul,abs_of_pos p,abs_sub_comm]
  exact (mul_le_mul_of_nonneg_left h p.le).trans_eq (by field_simp)

end Sweep

end Shape
end Chirp
#print axioms Chirp.Shape.Sweep.center_difference
#print axioms Chirp.Shape.Sweep.center_rate
#print axioms Chirp.Shape.Sweep.center_bias
