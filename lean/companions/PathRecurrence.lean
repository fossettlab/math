import PathStrong

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast

variable {I O : Finset ℤ} {n k : ℕ} {g d z : ℂ}

/-- Signed residual at the last common input. For n = 0 the power is
one even on the inactive band where g = 0. -/
def pivot (n : ℕ) (g d : ℂ) := d * (-d/g)^n

theorem pivot_sign (n : ℕ) (g d : ℂ) :
    pivot n g d = (-1:ℂ)^n * d^(n+1) / g^n := by
  rw [pivot,div_pow,show -d = (-1:ℂ)*d by ring,mul_pow,pow_succ]
  ring

lemma pivot_norm (n : ℕ) (g d : ℂ) :
    ‖pivot n g d‖ = ‖d‖ * ‖-d/g‖^n := by rw [pivot,norm_mul,norm_pow]

lemma power_bound {r : ℝ} (hp : 0 ≤ r) (hr : r ≤ 1) (i : ℕ) :
    r^(i+1) ≤ r := by
  rw [pow_succ]
  exact mul_le_of_le_one_left hp (pow_le_one₀ hp hr)

lemma pivot_step (hg : g ≠ 0) (d : ℂ) (i : ℕ) (a b : ℂ) :
    pivot (i+1) g d * b - pivot i g d * a = (-d/g)^(i+1) * (g*a+d*b) := by
  unfold pivot
  rw [pow_succ]
  field_simp
  ring

/-- A uniform inverse estimate one row at a time. Isolating the first row
keeps coefficient one on the leading term. -/
theorem propagate (x : Coeff I) {L : ℝ}
    (h : ∀ i : ℕ, i ≤ n → ‖g * val x ((i:ℤ)-1) + d * val x i‖ ≤ L)
    (start : val x (-1) = 0) (hg : 0 < n → g ≠ 0) (hd : ‖-d/g‖ ≤ 1) :
    ∀ a : ℕ, a ≤ n → ‖pivot a g d * val x a‖ ≤ (1+a*‖-d/g‖)*L := by
  intro a
  induction a with
  | zero =>
    intro _
    simpa [pivot,start] using h 0 (Nat.zero_le _)
  | succ a ih =>
    intro e
    have s := pivot_step (hg (by omega)) d a (val x a) (val x (a+1:ℕ))
    have t := h (a+1) e
    rw [Int.natCast_succ,add_sub_cancel_right] at t
    rw [Int.natCast_succ] at s
    calc
      _ ≤ ‖pivot (a+1) g d * val x (a+1:ℕ) - pivot a g d * val x a‖ +
          ‖pivot a g d * val x a‖ := norm_le_norm_sub_add _ _
      _ ≤ ‖-d/g‖*L + (1+a*‖-d/g‖)*L := by
        apply add_le_add _ (ih (by omega))
        rw [Int.natCast_succ,s,norm_mul,norm_pow]
        exact mul_le_mul (power_bound (norm_nonneg _) hd a) t (norm_nonneg _) (norm_nonneg _)
      _ = _ := by push_cast; ring

/-- Sum a leading coordinate and a uniform estimate on the other ones. -/
lemma distinguished (x : Coeff I) {a : ℤ} (ha : a ∈ I)
    {B L : ℝ} (hb : 0 ≤ B) (top : ‖val x a‖ ≤ L)
    (rest : ∀ i : I, i.val ≠ a → ‖x i‖ ≤ B) : ‖x‖ ≤ L + I.card * B := by
  apply (l1 x).trans
  let j : I := ⟨a,ha⟩
  calc
    _ ≤ ∑ i : I, ((if i = j then L else 0)+B) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : i = j
      · subst i
        rw [if_pos rfl]
        rw [get x ha] at top
        exact top.trans (le_add_of_nonneg_right hb)
      rw [if_neg h,zero_add]
      exact rest i (fun e => h (Subtype.ext e))
    _ = _ := by simp [Finset.sum_add_distrib]

end Paths
end Chirp
#print axioms Chirp.Paths.pivot_sign
#print axioms Chirp.Paths.pivot_step
#print axioms Chirp.Paths.propagate
