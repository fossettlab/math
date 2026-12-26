import LagModulation

open MeasureTheory Set Filter Topology Module
open scoped ContDiff Classical
noncomputable section
namespace Chirp
namespace Correction
open Expansion Rect AddCircle
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩
variable {α a b : ℝ} {k H : ℕ} {c : ℝ → ℂ}

/-- The coefficient as actually retained, with zero extension on the
auxiliary integer lattice. -/
def kept (H k : ℕ) (F : ℝ → ℂ) (l : ℤ) :=
  if keepLag H k l then lagCoeff F l else 0

theorem physical_lags (H k d : ℕ) :
    keepLag H k ((H:ℤ)-d) ↔ 0 < d ∧ d ≤ 2*H ∧ (k = 0 ∨ H < d) := by
  unfold keepLag
  split <;> omega

theorem tap_difference (α : ℝ) (k : ℕ) (c : ℝ → ℂ) (H d : ℕ) :
    correctedTap α k c H d - chirpTap α H d =
      (modulation α H d)⁻¹ * (returnScale H k * kept H k (returnSymbol α k c H) (H-d:ℤ)) := by
  simp only [correctedTap,kept,add_sub_cancel_left]

theorem tap_support {d : ℕ} (h : correctedTap α k c H d ≠ chirpTap α H d) :
    0 < d ∧ d ≤ 2*H ∧ (k = 0 ∨ H < d) := by
  rw [← physical_lags]
  by_contra e
  exact h (sub_eq_zero.mp (by rw [tap_difference,kept,if_neg e,mul_zero,mul_zero]))

/-- Reindex by d = H-l. Including d = 0 is harmless since it is never kept. -/
theorem finite_lags {f : ℤ → ℂ} (h : ∀ l, ¬keepLag H k l → f l = 0) :
    HasSum f (∑ d ∈ Finset.range (2*H+1), f (H-d:ℤ)) := by
  let u : ℕ → ℤ := fun d => (H:ℤ)-d
  have i : InjOn u ↑(Finset.range (2*H+1)) := by
    intro x _ y _ e
    unfold u at e
    omega
  rw [← Finset.sum_image (f := f) i]
  apply hasSum_sum_of_ne_finset_zero
  intro l e
  apply h l
  intro r
  apply e
  unfold keepLag at r
  refine Finset.mem_image.mpr ⟨((H:ℤ)-l).toNat, Finset.mem_range.mpr ?_,?_⟩
  · split at r <;> omega
  unfold u
  split at r <;> omega

lemma unit_fourier (n : ℤ) (z : UnitCircle) : ‖fourier n z‖ = 1 := Circle.norm_coe _

theorem kept_sum (H k : ℕ) (F : ℝ → ℂ) (z : UnitCircle) :
    HasSum (fun l => kept H k F l * fourier l z)
      (∑ d ∈ Finset.range (2*H+1), kept H k F (H-d:ℤ) * fourier (H-d:ℤ) z) :=
  finite_lags (k := k) fun _ m => by rw [kept,if_neg m,zero_mul]

end Correction
end Chirp
#print axioms Chirp.Correction.physical_lags
#print axioms Chirp.Correction.tap_difference
#print axioms Chirp.Correction.tap_support
#print axioms Chirp.Correction.finite_lags
#print axioms Chirp.Correction.kept_sum
