import CountPlateau
import CountUniform
import SectionThree

open Set Filter Topology
noncomputable section
namespace Chirp
namespace Counts

/-- The n_H part of the quadratic chirp theorem, in the manuscript's
one-based convention for j at critical powers. Here number is the strict
count for the H by H Hankel cut of the original taps. The statement
makes no assumption about a rectangle plan, limiting bracket or processor. -/
theorem section_four {α b : ℝ} (ha : 0 < α) (ht : α < 1) (hb : 0 < b) :
    (∀ j : ℕ, 0 < j →
      Tendsto (fun H : ℕ => (number α H (b * (H:ℝ)^(-((j:ℝ)/2))):ℝ) / H)
        atTop (𝓝 (curve α (j-1) b))) ∧
    (∀ (j : ℕ) (κ : ℝ), (j:ℝ)/2 < κ → κ < ((j:ℝ)+1)/2 →
      Tendsto (fun H : ℕ => (number α H (b * (H:ℝ)^(-κ)):ℝ) / H)
        atTop (𝓝 (if j = 0 then α/2 else 1 - α / (2*j*(j+1:ℝ))))) := by
  constructor
  · intro j hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact critical_count ha ht k hb
  intro j κ lo hi
  rw [← plateau_value ha ht]
  exact between_count ha ht j hb lo (by simpa only [half,Nat.cast_add,Nat.cast_one] using hi)

end Counts
end Chirp
#print axioms Chirp.Counts.section_four
