import ShapeDensity

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Shape

variable {A B d s : ℝ}

/-- An error at most A everywhere, plus at most B in a strip
of radius d. The bound is independent of the location s. -/
theorem strip_integral {f g : ℝ → ℝ} (hb : 0 ≤ B) (hd : 0 ≤ d)
    (mf : AEStronglyMeasurable f (volume.restrict (Ioo (-1:ℝ) 1)))
    (mg : AEStronglyMeasurable g (volume.restrict (Ioo (-1:ℝ) 1)))
    (gb : ∀ x ∈ Ioo (-1:ℝ) 1, |g x| ≤ B)
    (diff : ∀ x ∈ Ioo (-1:ℝ) 1, |f x - g x| ≤
      A + (Icc (s-d) (s+d)).indicator (fun _ => B) x) :
    |(∫ x in Ioo (-1:ℝ) 1, f x) - (∫ x in Ioo (-1:ℝ) 1, g x)| ≤ 2*A + 2*d*B := by
  let E := Icc (s-d) (s+d)
  have i (u : ℝ) : IntegrableOn (fun _ => u) (Ioo (-1:ℝ) 1) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have j := (i B).indicator (show MeasurableSet E from measurableSet_Icc)
  have p : IntegrableOn g (Ioo (-1:ℝ) 1) := (i B).mono' mg (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs]
    exact gb x hx)
  have h : ∀ᵐ x ∂volume.restrict (Ioo (-1:ℝ) 1),
      ‖(f-g) x‖ ≤ A + E.indicator (fun _ => B) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs]
    exact diff x hx
  have t := ((i A).add j).mono' (mf.sub mg) h
  have r : IntegrableOn f (Ioo (-1:ℝ) 1) := by simpa only [IntegrableOn,sub_add_cancel] using t.add p
  rw [← integral_sub' r p,← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le ((i A).add j) h).trans
  rw [integral_add' (i A) j,setIntegral_indicator measurableSet_Icc,setIntegral_const,
    setIntegral_const,smul_eq_mul,smul_eq_mul,Real.volume_real_Ioo]
  have w : volume.real (Ioo (-1:ℝ) 1 ∩ E) ≤ 2*d := by
    apply (measureReal_mono (inter_subset_right (s := Ioo (-1:ℝ) 1) (t := E))
      (μ := volume) measure_Icc_lt_top.ne).trans
    rw [Real.volume_real_Icc]
    exact max_le (by linarith) (by linarith)
  norm_num
  exact mul_le_mul_of_nonneg_right w hb

lemma strip_test {x y z : ℝ} (hy : |y| ≤ B) (ha : |z-y| ≤ A)
    (P Q : Prop) [Decidable P] [Decidable Q]
    (agree : x ∉ Icc (s-d) (s+d) → (P ↔ Q)) :
    |(if P then z else 0) - (if Q then y else 0)| ≤
      A + (Icc (s-d) (s+d)).indicator (fun _ => B) x := by
  have h := (abs_nonneg _).trans ha
  have k := (abs_nonneg _).trans hy
  by_cases e : x ∈ Icc (s-d) (s+d)
  · rw [indicator_of_mem e]
    have t : |z| ≤ A+B := by
      rw [← sub_add_cancel z y]
      exact (abs_add_le _ _).trans (add_le_add ha hy)
    split_ifs <;> (try simp only [sub_zero,zero_sub,abs_neg,abs_zero]) <;> linarith
  rw [indicator_of_notMem e,add_zero]
  simp only [agree e]
  split <;> simp [ha,h]

end Shape
end Chirp
#print axioms Chirp.Shape.strip_integral
#print axioms Chirp.Shape.strip_test
