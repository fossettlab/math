import SignedResidual

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast
open Rect Expansion

/-- The rank prescribed in Section 3. At resonance one more direction
is charged precisely when the complex coefficient in (5) is nonzero. -/
def charge (n k : ℕ) (a : ℂ) : ℕ :=
  if n < k ∨ (n = k ∧ a ≠ 0) then n+1 else n

/-- j = k+1, m = n+1. The tail starts after all m common positions. -/
structure Corrected {I O : Finset ℤ} (A : Coeff I →ₗ[ℂ] Coeff O)
    (n k : ℕ) (α v e C : ℝ) (g c : ℂ) : Prop where
  strong : ∀ i : ℕ, i < n → |A.singularValues i - ‖g‖| ≤ C*e
  gap : 0 < n → 1/2 ≤ ‖g‖
  weight_lower : 1/C ≤ W α n v
  short : n < k → |A.singularValues n - e^(n+1)*W α n v| ≤ C*e^(n+2)
  critical : n = k → |A.singularValues n - e^(k+1)*‖criticalTerm α v k c‖| ≤ C*e^(k+2)
  long : k < n → A.singularValues n ≤ C*e^(k+2)
  tail : ∀ i : ℕ, n < i → A.singularValues i ≤ C*e^(k+2)

def correctedCost (M : ℝ) : ℝ :=
  max (max (M+M) (max (upperCost M) (lowerCost M)+M))
    (max (M+upperCost M) (max (tailCost M) (shortCost M)))

namespace ReturnData
variable {I O : Finset ℤ} {n k : ℕ} {α v B M e : ℝ} {g d c : ℂ}
  (r : ReturnData I O n k α v B M e g d c)
include r

theorem spectrum {C : ℝ} (u : correctedCost M ≤ C) :
    Corrected (rectanglePath I O k g d (stepSize k e c)) n k α v e C g c := by
  obtain ⟨l,h⟩ := max_le_iff.mp u
  obtain ⟨a,b⟩ := max_le_iff.mp l
  obtain ⟨f,t⟩ := max_le_iff.mp h
  obtain ⟨p,q⟩ := max_le_iff.mp t
  have ep := r.ep
  have mc : M ≤ C := (le_add_of_nonneg_left r.mp.le).trans a
  refine ⟨?_,r.gap,(one_div_le_one_div_of_le r.mp mc).trans r.sharp_data.weight_lower,
    fun z => (r.early_weak z).trans (by gcongr),
    fun z => (r.critical_weak z).trans (by gcongr),fun z => (r.late_weak z).trans
      (by gcongr),?_⟩
  · intro i lt
    apply (r.shape.strong_bound _ _ _ _ lt).trans
    exact (add_le_add r.d_small r.z_small).trans (by rw [← add_mul]; gcongr)
  intro i lt
  apply (LinearMap.singularValues_antitone _ (show n+1 ≤ i from lt)).trans
  rcases le_or_gt k n with z|z
  · exact (r.late_tail z).trans (by gcongr)
  exact (r.early_tail z).trans (by gcongr)

end ReturnData

namespace Corrected
variable {I O : Finset ℤ} {A : Coeff I →ₗ[ℂ] Coeff O} {α v e C : ℝ}
  {n k : ℕ} {g c : ℂ} (s : Corrected A n k α v e C g c)
include s

theorem rank_test :
    A.singularValues (charge n k (criticalTerm α v k c)) ≤ C*e^(k+2) := by
  unfold charge
  split
  · exact s.tail _ (by omega)
  rename_i h
  rcases lt_trichotomy n k with b|b|b
  · exact False.elim (h (.inl b))
  · have u : criticalTerm α v k c = 0 := by_contra fun z => h (.inr ⟨b,z⟩)
    have w := (abs_le.mp (s.critical b)).2
    rwa [u,norm_zero,mul_zero,sub_zero] at w
  exact s.long b

theorem rank_approximation :
    ∃ F : Coeff I →ₗ[ℂ] Coeff O, finrank ℂ F.range ≤ charge n k (criticalTerm α v k c) ∧
      ‖(A-F).toContinuousLinearMap‖ ≤ C*e^(k+2) :=
  approximation A s.rank_test

end Corrected

end Paths
end Chirp
#print axioms Chirp.Paths.ReturnData.spectrum
#print axioms Chirp.Paths.Corrected.rank_test
#print axioms Chirp.Paths.Corrected.rank_approximation
