import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

namespace Periodic
open Finset
noncomputable section

/-- Phase zero is the retained residue. The phase decreases by one after 202 samples. -/
def phase (n : ℤ) := (n % 101 - n / 202) % 4
def credit (i : ℤ) : ℝ := if i = 0 then 0 else if i = 3 then 55 else
  if i = 2 then 151/2 else 105
def err (x : ℤ → ℂ) (n : ℤ) := (8 : ℂ) * x n +
  if phase (n+202) = 0 then 0 else (Real.sqrt 33 : ℂ) * x (n+202)

theorem young (u v : ℝ) (hu : 0 < u) (hv : 2112 ≤ u*v) (x y : ℂ) :
    ‖8*x + (Real.sqrt 33 : ℂ)*y‖^2 ≤ (64+u)*‖x‖^2 + (33+v)*‖y‖^2 := by
  have s := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 33)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  norm_num
  apply le_of_mul_le_mul_left _ hu
  have h := mul_le_mul_of_nonneg_right hv (sq_nonneg ‖y‖)
  have a := sq_nonneg (u * ‖x‖ - 8 * Real.sqrt 33 * ‖y‖)
  linear_combination a + h + (64+u)*‖y‖^2 * s

theorem local_bound (x : ℤ → ℂ) (n : ℤ) :
    ‖err x n‖^2 ≤ (169-credit (phase n))*‖x n‖^2 +
      credit (phase (n+202))*‖x (n+202)‖^2 := by
  have h : phase (n+202) = (phase n - 1) % 4 := by unfold phase; omega
  have hl : 0 ≤ phase n := Int.emod_nonneg _ (by decide)
  have hu : phase n < 4 := Int.emod_lt_of_pos _ (by decide)
  unfold err
  rw [h]
  interval_cases e : phase n
  · norm_num [credit]
    convert young 105 22 (by norm_num) (by norm_num) (x n) (x (n+202)) using 1
    ring
  · norm_num [credit, norm_mul, mul_pow]
  · norm_num [credit]
    convert young (59/2) 72 (by norm_num) (by norm_num) (x n) (x (n+202)) using 1
    ring
  · norm_num [credit]
    convert young 50 (85/2) (by norm_num) (by norm_num) (x n) (x (n+202)) using 1
    ring

/-- Any finite set of output indices. The support of x is contained in F. -/
theorem gain (x : ℤ → ℂ) (F I : Finset ℤ) (hx : ∀ n ∉ F, x n = 0) :
    ∑ n ∈ I, ‖err x n‖^2 ≤ 169 * ∑ n ∈ F, ‖x n‖^2 := by
  let a := fun n => (169-credit (phase n))*‖x n‖^2
  let b := fun n => credit (phase n)*‖x n‖^2
  have ha : ∀ n, 0 ≤ a n := by
    intro n
    apply mul_nonneg _ (sq_nonneg _)
    unfold credit
    split_ifs <;> norm_num
  have hb : ∀ n, 0 ≤ b n := by
    intro n
    apply mul_nonneg _ (sq_nonneg _)
    unfold credit
    split_ifs <;> norm_num
  have cover (J : Finset ℤ) (f : ℤ → ℝ) (pos : ∀ n, 0 ≤ f n)
      (zero : ∀ n ∉ F, f n = 0) : ∑ n ∈ J, f n ≤ ∑ n ∈ F, f n := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₁ := J) (s₂ := F))
      (fun n _ _ => pos n))
    exact le_of_eq (sum_subset subset_union_right (fun n _ hn => zero n hn)).symm
  have qa := cover I a ha (by intro n hn; simp [a,hx n hn])
  have qb := cover (I.image (fun n => n+202)) b hb (by intro n hn; simp [b,hx n hn])
  rw [sum_image (by intro i _ j _ e; dsimp at e; omega)] at qb
  refine (sum_le_sum (fun i _ => local_bound x i)).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add qa qb).trans ?_
  rw [← sum_add_distrib, mul_sum]
  exact le_of_eq (sum_congr rfl fun i _ => by unfold a b; ring)

/-- The two blocks of residue class zero per period each contain 26
retained samples. All other blocks contain 25. -/
def ordinal (n : ℤ) :=
  let b := n / 101
  25*b + 2*(b/8) + min (b%8) 2 + (n%101)/4

def slot (n : ℤ) := ordinal n % 26

theorem clock (n : ℤ) : phase (n+808) = phase n ∧ slot (n+808) = (slot n + 202) % 26 := by
  have hb : (n+808)/101 = n/101 + 8 := by omega
  have hr : (n+808)%101 = n%101 := by omega
  have he : ordinal (n+808) = ordinal n + 202 := by
    unfold ordinal
    dsimp only
    rw [hb, hr, show (n/101 + 8)%8 = n/101%8 by omega,
      show (n/101 + 8)/8 = n/101/8 + 1 by omega]
    ring
  unfold phase slot
  rw [he]
  omega

theorem separate (i j : ℤ) (hi : phase i = 0) (hj : phase j = 0)
    (lt : i < j) (near : j < i+101) : slot i ≠ slot j := by
  have h : ordinal i < ordinal j ∧ ordinal j < ordinal i + 26 := by
    unfold phase at hi hj
    unfold ordinal
    dsimp only
    have ii : i%101 = 4*(i%101/4)+i/202%4 := by omega
    have jj : j%101 = 4*(j%101/4)+j/202%4 := by omega
    have div (m : ℤ) : m/202 = m/101/2 := (Int.ediv_ediv_of_nonneg (x := m) (z := 2) (by decide : (0:ℤ) ≤ 101)).symm
    have half (m : ℤ) : m/2%4 = m%8/2 := by
      have eq : m/2/4 = m/8 := Int.ediv_ediv_of_nonneg (by decide)
      omega
    have hh : i/202%4 = i/101%8/2 := by rw [div,half]
    have kk : j/202%4 = j/101%8/2 := by rw [div,half]
    have b : i / 101 = j / 101 ∨ j / 101 = i / 101 + 1 := by omega
    rcases b with b | b
    · have eq : i / 202 = j / 202 := by rw [div, div j, b]
      rw [b]
      omega
    · have hl : 0 ≤ i / 101 % 8 := by omega
      have hu : i / 101 % 8 < 8 := by omega
      simp only [min_def]
      interval_cases e : i / 101 % 8 <;> split_ifs <;> omega
  unfold slot
  omega

def address (i : ℤ) : Fin 26 := ⟨(slot i).toNat, by unfold slot; omega⟩

/-- State before sample n. Output is read before the overwrite. -/
def state (x : ℤ → ℂ) : ℕ → Fin 26 → ℂ
  | 0 => fun _ => 0
  | n+1 => fun j => if phase n = 0 ∧ address n = j then x n else state x n j

theorem retained (x : ℤ → ℂ) (start : ∀ i < 0, x i = 0) (i : ℤ) (hi : phase i = 0)
    (t : ℕ) (lo : i < t) (high : (t : ℤ) ≤ i+101) : state x t (address i) = x i := by
  induction t with
  | zero => exact (start i (by omega)).symm
  | succ t ih =>
    rw [state]
    dsimp only
    split_ifs with h
    · by_cases e : i = t
      · rw [e]
      have a := separate i t hi h.1 (by omega) (by omega)
      have b := congrArg Fin.val h.2
      simp only [address] at b
      unfold slot at a b
      omega
    · apply ih _ (by omega)
      by_contra! bad
      have e : i = t := by omega
      exact h ⟨e ▸ hi, by rw [e]⟩

def output (x : ℤ → ℂ) (t : ℕ) : ℂ :=
  let i := (t : ℤ)-101
  if phase i = 0 then (Real.sqrt 33 : ℂ) * state x t (address i) else 0

def exactOutput (x : ℤ → ℂ) (t : ℕ) : ℂ :=
  (Real.sqrt 33 : ℂ) * x (t-101 : ℤ) + 8 * x (t-303 : ℤ)

theorem realized (x : ℤ → ℂ) (start : ∀ i < 0, x i = 0) (t : ℕ) :
    exactOutput x t - output x t = err x (t-303) := by
  unfold exactOutput output err
  dsimp only
  rw [show (t:ℤ)-303+202 = t-101 by omega]
  split_ifs with h
  · rw [retained x start _ h t (by omega) (by omega)]
    ring
  · ring

theorem processor (x : ℤ → ℂ) (start : ∀ i < 0, x i = 0)
    (F : Finset ℤ) (hx : ∀ n ∉ F, x n = 0) (I : Finset ℕ) :
    ∑ t ∈ I, ‖exactOutput x t - output x t‖^2 ≤ 169 * ∑ i ∈ F, ‖x i‖^2 := by
  have h := gain x F (I.image (fun t : ℕ => (t:ℤ)-303)) hx
  rw [sum_image (by intro i _ j _ eq; dsimp at eq; omega)] at h
  simp_rw [realized x start]
  exact h

theorem period (n : ℤ) : phase (n+10504) = phase n ∧ address (n+10504) = address n := by
  have h : ∀ k : ℕ, phase (n+808*k) = phase n ∧
      slot (n+808*k) = (slot n + 202*k) % 26 := by
    intro k
    induction k with
    | zero => simp [slot]
    | succ k ih =>
      rw [show n+808*((k+1:ℕ):ℤ) = n+808*k+808 by push_cast; ring,
        (clock _).1, (clock _).2, ih.1, ih.2]
      exact ⟨rfl, by omega⟩
  have he := h 13
  norm_num at he
  refine ⟨he.1, Fin.ext ?_⟩
  simp only [address, he.2]
  unfold slot
  omega

def other (x : ℤ → ℂ) (t : ℤ) := x (t-101) + 4*x (t-202) + 8*x (t-303)

theorem zero_processor (x : ℤ → ℂ) (F I : Finset ℤ) (hx : ∀ n ∉ F, x n = 0) :
    ∑ t ∈ I, ‖other x t‖^2 ≤ 169 * ∑ i ∈ F, ‖x i‖^2 := by
  have shift (k : ℤ) : ∑ t ∈ I, ‖x (t-k)‖^2 ≤ ∑ i ∈ F, ‖x i‖^2 := by
    let J := I.image (fun t => t-k)
    have eq : ∑ t ∈ I, ‖x (t-k)‖^2 = ∑ t ∈ J, ‖x t‖^2 :=
      (sum_image (f := fun t => ‖x t‖^2) (by intro i _ j _ h; dsimp at h; omega)).symm
    rw [eq]
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₁ := J) (s₂ := F))
      (fun n _ _ => sq_nonneg _))
    exact le_of_eq (sum_subset subset_union_right (fun n _ hn => by simp [hx n hn])).symm
  have bound (a b c : ℂ) :
      ‖a + 4*b + 8*c‖^2 ≤ 13*‖a‖^2 + 52*‖b‖^2 + 104*‖c‖^2 := by
    have h := (norm_add_le (a+4*b) (8*c)).trans
      (add_le_add_left (norm_add_le a (4*b)) _)
    norm_num [norm_mul] at h
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    nlinarith [sq_nonneg (‖a‖-‖b‖), sq_nonneg (‖b‖-‖c‖), sq_nonneg (‖a‖-‖c‖)]
  refine (sum_le_sum (s := I) fun t _ => bound (x (t-101)) (x (t-202)) (x (t-303))).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  linarith [shift 101, shift 202, shift 303]

/-- Section 3.1 selects exactly the same indices as the rotating slots. -/
theorem mask (i : ℤ) : phase i = 0 ↔ i%101%4 = i/101/2%4 := by
  unfold phase
  rw [Int.ediv_ediv_of_nonneg (by decide : (0:ℤ) ≤ 101)]
  omega

theorem paper_output (x : ℤ → ℂ) (start : ∀ i < 0, x i = 0) (t : ℕ) :
    let i := (t:ℤ)-101
    output x t = if i%101%4 = i/101/2%4 then (Real.sqrt 33 : ℂ)*x i else 0 := by
  dsimp only [output]
  simp only [← mask]
  split_ifs with h
  · rw [retained x start _ h t (by omega) (by omega)]
  · rfl

#print axioms paper_output
#print axioms zero_processor
#print axioms period
#print axioms processor
#print axioms separate
#print axioms gain
end
end Periodic
