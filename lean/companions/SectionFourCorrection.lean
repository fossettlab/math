import MaskCertificate
import MaskDirect
import SectionFour

open MeasureTheory Set Filter Topology Module
open scoped ContDiff Classical
noncomputable section
namespace Chirp
namespace Correction
open Expansion Rect Paths Counts
variable {α b δ ν η v l u : ℝ} {k H : ℕ}

theorem curve_antitone (ha : 0 < α) (k : ℕ) : Antitone (curve α k) := by
  intro a b h
  obtain ⟨i,t⟩ := density_integral α k b
  obtain ⟨j,w⟩ := density_integral α k a
  rw [← t,← w]
  apply setIntegral_mono_on i j measurableSet_Ioo
  intro v hv
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (layer_bounds ha hv k).1
  simp only [test,← test_weight hv α b k,← test_weight hv α a k]
  split_ifs <;> linarith

/-- The fixed-margin form. Choose the correction before taking the
horizon limit. Its frequency support and cost are independent of η. -/
theorem fixed_correction (ha : 0 < α) (ht : α < 1) (k : ℕ) (hd : 0 < δ)
    (hl : 2*δ < b) (hn : 0 < ν) :
    ∃ D : Design α k b δ,
      volume.real {v ∈ Ioo (0:ℝ) 1 | 0 < layer α k v ∧ D.zeta v ≠ 1} < ν ∧
      curve α k (b-2*δ) ≤ D.cost ∧ D.cost < curve α k (b-2*δ) + ν ∧
      ∀ η : ℝ, 0 < η → ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℕ in atTop,
        ∃ n : ℕ, Certificate α k b δ (curve α k (b-2*δ)+ν+η) D.c C H n := by
  obtain ⟨D,s⟩ := design_exists ha ht k hd hl hn
  exact ⟨D,D.zeta_mass.trans_lt s,D.cost_bounds.1,
    D.cost_bounds.2.trans_lt (by linarith),fun _ h => D.certificate s h le_rfl⟩

/-- The correction step of Section 4 for j=k+1. For any rank fraction
above the strict curve at b, a single smooth function suffices for every
large horizon. This ends at a matrix approximation and a gain budget. -/
theorem section_four_correction (ha : 0 < α) (ht : α < 1) (k : ℕ) (hb : 0 < b)
    {x : ℝ} (hx : curve α k b < x) :
    ∃ δ : ℝ, 0 < δ ∧ 2*δ < b ∧ ∃ D : Design α k b δ,
      ContDiff ℝ ∞ D.c ∧ HasCompactSupport D.c ∧
      (∀ v ∈ tsupport D.c, v ∈ Ioo (0:ℝ) 1 ∧ v ≠ α ∧ 0 < layer α k v ∧ W α k v ≤ b-δ) ∧
      (∀ v, ‖D.c v‖ ≤ b-δ) ∧ curve α k b ≤ D.cost ∧ D.cost < x ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℕ in atTop, ∃ n : ℕ, Certificate α k b δ x D.c C H n := by
  have pos : ∀ᶠ a : ℝ in 𝓝[<] b, 0 < a := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hb)
  have t := (curve_continuous α k hb).continuousWithinAt (s := Iio b)
  obtain ⟨a,hp,ha',u⟩ := (pos.and ((show ∀ᶠ a : ℝ in 𝓝[<] b, a < b from
    self_mem_nhdsWithin).and (t.eventually (gt_mem_nhds hx)))).exists
  change curve α k a < x at u
  let δ := (b-a)/2
  have hd : 0 < δ := half_pos (sub_pos.mpr ha')
  have hl : 2*δ < b := by unfold δ; linarith
  rw [show a = b-2*δ by unfold δ; ring] at u
  let ν := (x-curve α k (b-2*δ))/2
  have hn := half_pos (sub_pos.mpr u)
  obtain ⟨D,s⟩ := design_exists ha ht k hd hl hn
  refine ⟨δ,hd,hl,D,D.smooth,D.compact,fun _ h => D.support_spec h,D.budget,
    (curve_antitone ha k (by linarith : b-2*δ ≤ b)).trans D.cost_bounds.1,
    D.cost_bounds.2.trans_lt (by linarith),?_⟩
  exact D.certificate s (show 0 < ν from hn) (by unfold ν; linarith)

end Correction
end Chirp
#print axioms Chirp.Correction.curve_antitone
#print axioms Chirp.Correction.fixed_correction
#print axioms Chirp.Correction.section_four_correction
