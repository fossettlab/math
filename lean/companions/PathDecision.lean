import PathThreshold

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast
open Rect Expansion

def prediction (α : ℝ) (n k : ℕ) (v b : ℝ) :=
  if n < k ∨ (n = k ∧ b < W α n v) then n+1 else n

theorem test_weight {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (α b : ℝ) (k : ℕ) :
    b < W α k v ↔ contributes α k b v := lt_div_iff₀ (wave_pos _ hv)

namespace Sharp
variable {I O : Finset ℤ} {A : Coeff I →ₗ[ℂ] Coeff O} {α v e C b : ℝ}
  {n : ℕ} {g : ℂ} (s : Sharp A n α v e C g) (h : Small C b e)
include s h

/-- Strict margins in both directions, even when a carrier lands on a tie. -/
theorem sandwich (k : ℕ) :
    prediction α n k v (b+C*e^2) ≤ Fintype.card (active A (b*e^(k+1))) ∧
    Fintype.card (active A (b*e^(k+1))) ≤ prediction α n k v (b-C*e^2) := by
  have p := h.pos
  have hb := h.level
  have l := s.at_least h k
  have u := s.at_most h k
  have t := gt_iff (n := n) A (by positivity : 0 ≤ b*e^(k+1))
  unfold prediction
  constructor
  · split
    · rename_i a
      apply Nat.succ_le_of_lt
      apply t.mp
      rcases a with a|⟨rfl,a⟩
      · exact s.short h a
      have r := (abs_le.mp s.weak).1
      rw [pow_add e (n+1) 2] at r
      linarith [mul_lt_mul_of_pos_left a (by positivity : 0 < e^(n+1))]
    exact l
  split
  · exact u
  rename_i a
  apply not_lt.mp
  intro x
  have m := t.mpr x
  rcases lt_trichotomy n k with c|rfl|c
  · exact a (.inl c)
  · apply a
    refine .inr ⟨rfl,?_⟩
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ e^(n+1))
    have r := (abs_le.mp s.weak).2
    rw [pow_add e (n+1) 2] at r
    linarith
  exact (s.long h c).not_ge m.le

theorem exact_count (k : ℕ) (away : n = k → C*e^2 < |W α n v - b|) :
    Fintype.card (active A (b*e^(k+1))) = prediction α n k v b := by
  obtain ⟨l,u⟩ := s.sandwich h k
  by_cases eq : n = k
  · subst k
    simp only [prediction,lt_self_iff_false,true_and,false_or] at l u ⊢
    have t := zero_le_one.trans h.big
    have a := mul_nonneg t (sq_nonneg e)
    rcases lt_abs.mp (away rfl) with z|z
    · rw [if_pos (by linarith)] at l
      rw [if_pos (by linarith)]
      exact le_antisymm (s.at_most h n) l
    rw [if_neg (by linarith)] at u
    rw [if_neg (by linarith)]
    exact le_antisymm u (s.at_least h n)
  simp only [prediction,eq,false_and,or_false] at l u ⊢
  exact le_antisymm u l

end Sharp

end Paths
end Chirp
#print axioms Chirp.Paths.test_weight
#print axioms Chirp.Paths.Sharp.sandwich
#print axioms Chirp.Paths.Sharp.exact_count
