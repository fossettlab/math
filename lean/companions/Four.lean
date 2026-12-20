import Mathlib.Tactic
import Antipodes
import Dilation

/-! Five silent output blocks produced by the input weights 1,2,2,1
in alternating blocks. We omit the common normalization by √10. -/
namespace Four
noncomputable section
open Module

def weights (a : ℝ) : Fin 5 → ℝ := ![a, 2*a+8, 2*a+16, a+16, 8]

theorem separation : 1690 < ∑ i, weights (Real.sqrt 33) i ^ 2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 33)
  have ha := Real.sqrt_nonneg 33
  have ht : 91/16 < Real.sqrt 33 := by nlinarith
  simp [weights, Fin.sum_univ_succ]
  nlinarith

variable {X S : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

def target (x : X) (i : Fin 5) := (weights (Real.sqrt 33) i : ℂ) • x

def Good (E : X → Fin 4 → S) (D : (Fin 4 → S) → Fin 5 → X) : Prop :=
  ∀ x : X, ‖x‖ = 1 → ∑ i, ‖target x i - D (E x) i‖^2 ≤ (1690 : ℝ)

theorem no_collision (E : X → Fin 4 → S) (D : (Fin 4 → S) → Fin 5 → X)
    (h : Good E D) (x : X) (hx : ‖x‖ = 1) (eq : E x = E (-x)) : False := by
  have p := h x hx
  have q := h (-x) (by simpa using hx)
  rw [← eq] at q
  have r : ∑ i, 2 * weights (Real.sqrt 33) i ^ 2 ≤
      ∑ i, (‖target x i - D (E x) i‖^2 + ‖target (-x) i - D (E x) i‖^2) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have neg : target (-x) i = - target x i := by simp [target]
    have a := norm_sub_le (target x i - D (E x) i) (target (-x) i - D (E x) i)
    rw [sub_sub_sub_cancel_right, neg, sub_neg_eq_add, ← two_smul ℂ, norm_smul] at a
    have b : ‖target x i‖^2 = weights (Real.sqrt 33) i ^ 2 := by
      rw [target, norm_smul, Complex.norm_real, hx, mul_one, Real.norm_eq_abs, sq_abs]
    norm_num at a
    rw [← neg] at a
    nlinarith [sq_nonneg (‖target x i - D (E x) i‖ - ‖target (-x) i - D (E x) i‖),
      pow_le_pow_left₀ (by positivity) a 2]
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at r
  linarith [separation]

variable [NormedAddCommGroup S] [NormedSpace ℂ S]
variable [FiniteDimensional ℂ X] [FiniteDimensional ℂ S]

theorem continuous_lower (bu : Forecast.RealAntipodes)
    (E : X → Fin 4 → S) (D : (Fin 4 → S) → Fin 5 → X)
    (he : Continuous E) (h : Good E D) : finrank ℂ X ≤ 4 * finrank ℂ S := by
  by_contra! lt
  have hdim : finrank ℂ (Fin 4 → S) < finrank ℂ X := by
    simpa [Module.finrank_pi_fintype] using lt
  obtain ⟨x,hx,eq⟩ := Forecast.complex_antipodes bu hdim E he
  exact no_collision E D h x hx eq

theorem linear_lower (E : X →ₗ[ℂ] (Fin 4 → S)) (D : (Fin 4 → S) → Fin 5 → X)
    (h : Good E D) : finrank ℂ X ≤ 4 * finrank ℂ S := by
  by_contra! lt
  have hdim : finrank ℂ (Fin 4 → S) < finrank ℂ X := by
    simpa [Module.finrank_pi_fintype] using lt
  obtain ⟨u,hu,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := E) hdim)
  have hzero : E u = 0 := hu
  exact no_collision E D h _ (norm_smul_inv_norm (𝕜 := ℂ) hne) (by simp [hzero])

theorem at_101 (E : X →ₗ[ℂ] (Fin 4 → S)) (D : (Fin 4 → S) → Fin 5 → X)
    (h : Good E D) (hd : finrank ℂ X = 101) : 26 ≤ finrank ℂ S := by
  have := linear_lower E D h
  omega

open Dilation

def test (x : X) (t : ℕ) : X :=
  if t = 0 ∨ t = 6 then x else if t = 2 ∨ t = 4 then (2:ℂ) • x else 0

def records (step : ℕ → S → X → S) (s : S) (x : X) (j : Fin 4) :=
  run step s (test x) (2*j.val+1)

def decode (step : ℕ → S → X → S) (out : ℕ → S → X → X)
    (u : Fin 4 → S) (j : Fin 5) :=
  if hj : j.val < 4 then out (2*j.val+1) (u ⟨j.val,hj⟩) 0
  else out 9 (step 8 (step 7 (u 3) 0) 0) 0

omit [FiniteDimensional ℂ X] [FiniteDimensional ℂ S] [NormedAddCommGroup S]
  [NormedSpace ℂ S] in
theorem silent (step : ℕ → S → X → S) (out : ℕ → S → X → X)
    (s : S) (x : X) (j : Fin 5) :
    decode step out (records step s x) j =
      out (2*j.val+1) (run step s (test x) (2*j.val+1)) (test x (2*j.val+1)) := by
  fin_cases j <;> rfl

def odd (w : ℕ → X) (i : Fin 5) :=
  (Real.sqrt 33 : ℂ) • w (2*i.val) +
    if i.val = 0 then 0 else (8:ℂ) • w (2*i.val-2)

omit [FiniteDimensional ℂ X] in
theorem test_output (x : X) (i : Fin 5) : odd (test x) i = target x i := by
  fin_cases i <;> norm_num [odd, test, target, weights] <;> module

def Observed (step : ℕ → S → X → S) (out : ℕ → S → X → X) (s : S) : Prop :=
  ∀ w : ℕ → X, (∀ k ≥ 10, w k = 0) →
    ∑ j : Fin 5, ‖odd w j - out (2*j.val+1) (run step s w (2*j.val+1))
      (w (2*j.val+1))‖^2 ≤ 169 * ∑ i ∈ Finset.range 10, ‖w i‖^2

omit [FiniteDimensional ℂ X] [FiniteDimensional ℂ S] [NormedAddCommGroup S]
  [NormedSpace ℂ S] in
theorem restriction (step : ℕ → S → X → S) (out : ℕ → S → X → X)
    (s : S) (gain : Observed step out s) :
    Good (records step s) (decode step out) := by
  intro x hx
  have h := gain (test x) (by intro k hk; simp [test, show k ≠ 0 by omega,
    show k ≠ 2 by omega, show k ≠ 4 by omega, show k ≠ 6 by omega])
  simp_rw [test_output] at h
  simp_rw [silent]
  apply h.trans
  norm_num [Finset.sum_range_succ, test, norm_smul, hx]

theorem block_lower (step : ℕ → S → X → S) (out : ℕ → S → X → X) (s : S)
    (gain : Observed step out s)
    (lin : ∃ E : X →ₗ[ℂ] (Fin 4 → S), ⇑E = records step s)
    (hd : finrank ℂ X = 101) : 26 ≤ finrank ℂ S := by
  obtain ⟨E,he⟩ := lin
  apply at_101 E (decode step out) _ hd
  rw [he]
  exact restriction step out s gain

theorem linear_processor (T : ℕ → (S × X) →ₗ[ℂ] S)
    (out : ℕ → S → X → X)
    (gain : Observed (fun i s x => T i (s,x)) out 0)
    (hd : finrank ℂ X = 101) : 26 ≤ finrank ℂ S := by
  let step := fun i (s : S) (x : X) => T i (s,x)
  have lin : ∀ n : ℕ, ∃ e : X →ₗ[ℂ] S, ∀ x, e x = run step 0 (test x) n := by
    intro n
    induction n with
    | zero => exact ⟨0, fun _ => rfl⟩
    | succ n ih =>
      obtain ⟨e,he⟩ := ih
      let b : X →ₗ[ℂ] X := if n = 0 ∨ n = 6 then LinearMap.id else
        if n = 2 ∨ n = 4 then (2:ℂ) • LinearMap.id else 0
      have hb : ∀ x, b x = test x n := by
        intro x
        unfold b test
        split_ifs <;> rfl
      exact ⟨(T n).comp (e.prod b), fun x => by
        change T n (e x,b x) = _
        rw [he,hb]; rfl⟩
  choose e he using lin
  apply block_lower step out 0 gain _ hd
  exact ⟨LinearMap.pi (fun j : Fin 4 => e (2*j.val+1)), by
    funext x j; exact he _ x⟩

#print axioms linear_processor
#print axioms block_lower
#print axioms continuous_lower
#print axioms linear_lower
#print axioms at_101
end
end Four
