import PathSharp

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast

namespace Shape
variable {I O : Finset ℤ} {n : ℕ}

/-- The inactive one-position path needs no assumption on the gain. -/
theorem single_sharp (S : Shape I O 0) (k : ℕ) (g d : ℂ) :
    (rectanglePath I O k g d 0).singularValues 0 = ‖d‖ := by
  have h : 0 < (0:ℕ) → g ≠ 0 := by simp
  apply le_antisymm
  · simpa [pivot] using S.sharp_upper (d := d) k h
  simpa [geomEnergy,pivot] using S.sharp_lower (d := d) k h

/-- When j = m = 1, the correction and the diagonal coincide.
This covers exact cancellation as well as the inactive sweep. -/
theorem single_return (S : Shape I O 0) (g d z : ℂ) :
    (rectanglePath I O 0 g d z).singularValues 0 = ‖d+z‖ ∧
      ∀ i : ℕ, 0 < i → (rectanglePath I O 0 g d z).singularValues i = 0 := by
  have e : rectanglePath I O 0 g d z = rectanglePath I O 0 g (d+z) 0 := by
    simp [rectanglePath,add_smul,add_assoc]
  rw [e]
  exact ⟨S.single_sharp _ _ _,fun _ h => S.sharp_tail 0 _ _ h⟩

theorem sharp_rank (S : Shape I O n) (k : ℕ) {g d : ℂ}
    (hg : 0 < n → g ≠ 0) (hd : d ≠ 0) :
    finrank ℂ (rectanglePath I O k g d 0).range = n+1 := by
  have p : pivot n g d ≠ 0 := by
    by_cases h : n = 0
    · simp [pivot,h,hd]
    exact mul_ne_zero hd (pow_ne_zero _ (div_ne_zero (neg_ne_zero.mpr hd)
      (hg (Nat.pos_of_ne_zero h))))
  have lo := (div_pos (norm_pos_iff.mpr p) (energy_pos _ _)).trans_le (S.sharp_lower k hg)
  rw [LinearMap.singularValues_pos_iff_lt_finrank_range] at lo
  exact le_antisymm ((LinearMap.singularValues_eq_zero_iff_le_finrank_range _).mp
    (S.sharp_tail _ _ _ (Nat.lt_succ_self _))) lo

/-- The uncorrected rectangular block at any finite length. The number
of common positions is n+1. No small-ratio hypothesis is required. -/
theorem bidiagonal (S : Shape I O n) (k : ℕ) {g : ℂ} (d : ℂ) (hg : 0 < n → g ≠ 0) :
    let A := rectanglePath I O k g d 0
    let r := ‖-d/g‖
    let R := ‖d‖ * r^n
    let T := geomEnergy n r
    (∀ i : ℕ, i < n → |A.singularValues i - ‖g‖| ≤ ‖d‖) ∧
    R/T ≤ A.singularValues n ∧ A.singularValues n ≤ R/Real.sqrt T ∧
    |A.singularValues n - R| ≤ R*r^2 ∧
    (∀ i : ℕ, n < i → A.singularValues i = 0) ∧
    (d ≠ 0 → finrank ℂ A.range = n+1) := by
  dsimp only
  rw [← pivot_norm]
  refine ⟨?_,S.sharp_lower k hg,S.sharp_geometric_upper k hg,S.sharp_error k hg,
    fun _ h => S.sharp_tail k g d h,S.sharp_rank k hg⟩
  intro i h
  simpa only [norm_zero,add_zero] using S.strong_bound k g d 0 h

end Shape

end Paths
end Chirp
#print axioms Chirp.Paths.Shape.single_sharp
#print axioms Chirp.Paths.Shape.single_return
#print axioms Chirp.Paths.Shape.sharp_rank
#print axioms Chirp.Paths.Shape.bidiagonal
