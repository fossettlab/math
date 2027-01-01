import CausalSandwich
import CausalFinite

open Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Causal
open Expansion Paths Counts
variable {α b : ℝ}

/-- Both parts of the quadratic chirp theorem. f is already normalized
by H. The direct coefficient in the memory fractions can vary with H. -/
def Law (α b : ℝ) (f : ℕ → ℝ → ℝ) : Prop :=
  (∀ j : ℕ, 0 < j →
    Tendsto (fun H : ℕ => f H (b * (H:ℝ)^(-((j:ℝ)/2))))
      atTop (𝓝 (curve α (j-1) b))) ∧
  (∀ (j : ℕ) (κ : ℝ), (j:ℝ)/2 < κ → κ < ((j:ℝ)+1)/2 →
    Tendsto (fun H : ℕ => f H (b * (H:ℝ)^(-κ)))
      atTop (𝓝 (if j = 0 then α/2 else 1 - α / (2*j*(j+1:ℝ)))))

theorem processor_law (ha : 0 < α) (ht : α < 1) (hb : 0 < b)
    {d : ℕ → ℂ} {f : ℕ → ℝ → ℝ}
    (mid : Between (normalized α) f (linearFraction α d))
    (mono : ∀ H, AntitoneOn (f H) (Ioi 0)) : Law α b f := by
  have bounds := processor_bracket d ha ht
  constructor
  · intro j hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact critical bounds mid k hb
  intro j κ lo hi
  rw [← plateau_value ha ht]
  exact between_scales ha bounds (strong_count ha ht) mid mono j hb lo
    (by simpa only [half,Nat.cast_add,Nat.cast_one] using hi)

/-- Unconditional stationary linear memory limit, including every
critical coefficient and every open interval between transitions. -/
theorem stationary_law (ha : 0 < α) (ht : α < 1) (hb : 0 < b) (d : ℕ → ℂ) :
    Law α b (linearFraction α d) :=
  processor_law ha ht hb (linear_between d) (linear_anti d)

/-- General causal memory with continuous prefix encoders, using the
in-tree proof of the positive-dimensional real sphere theorem. -/
theorem general_law
    (ha : 0 < α) (ht : α < 1) (hb : 0 < b) (d : ℕ → ℂ) :
    Law α b (generalFraction α d) :=
  processor_law ha ht hb (general_between d Sphere.real_antipodes) (general_anti d)

/-- The three limits in the quadratic chirp theorem. No external
cut, realization, or antipodal hypothesis remains. -/
theorem quadratic_chirp
    (ha : 0 < α) (ht : α < 1) (hb : 0 < b) (d : ℕ → ℂ) :
    Law α b (normalized α) ∧ Law α b (generalFraction α d) ∧ Law α b (linearFraction α d) :=
  ⟨section_four ha ht hb,general_law ha ht hb d,stationary_law ha ht hb d⟩

end Causal
end Chirp
#print axioms Chirp.Causal.processor_law
#print axioms Chirp.Causal.stationary_law
#print axioms Chirp.Causal.general_law
#print axioms Chirp.Causal.quadratic_chirp
