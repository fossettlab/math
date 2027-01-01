import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic
open Finset MeasureTheory
noncomputable section
namespace Chirp

lemma telescoping {x : ℝ} (hx : 0 < x) {p : ℕ} (hp : 0 < p) :
    1/(x+1)^(p+1) ≤ 1/x^p - 1/(x+1)^p := by
  have h : x^p ≤ (x+1)^p - (x+1)^(p-1) := by
    rw [show (x+1)^p = (x+1)^(p-1)*(x+1) from by
      rw [← pow_succ, Nat.sub_add_cancel hp]]
    calc
      _ = x^(p-1)*x := by rw [← pow_succ, Nat.sub_add_cancel hp]
      _ ≤ (x+1)^(p-1)*x := by gcongr; linarith
      _ = _ := by ring
  have he : (x+1)^p = (x+1)^(p-1)*(x+1) := by rw [← pow_succ, Nat.sub_add_cancel hp]
  have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ x+1 by positivity)
  have h'' : x^p ≤ (x+1)^p := by gcongr; linarith
  rw [pow_succ]
  field_simp
  nlinarith

lemma side_bound {H C : ℝ} (hH : 1 ≤ H) (hc : 0 ≤ C) {p : ℕ} (hp : 0 < p)
    (f : ℕ → ℝ) (nn : ∀ n, 0 ≤ f n)
    (hf : ∀ n, f n ≤ C/(H+n)^(p+1)) :
    Summable f ∧ ∑' n, f n ≤ 2*C/H^p := by
  have hh : 0 < H := by linarith
  have bd (n : ℕ) : ∑ i ∈ range n, f i ≤ 2*C/H^p := by
    cases n with
    | zero => simp; positivity
    | succ n =>
      rw [sum_range_succ']
      let g := fun i : ℕ => C/(H+i)^p
      have e (i : ℕ) : f (i+1) ≤ g i - g (i+1) := by
        apply (hf _).trans
        unfold g
        rw [Nat.cast_add,Nat.cast_one,← add_assoc]
        simpa only [mul_sub,mul_one_div] using mul_le_mul_of_nonneg_left
          (telescoping (show 0 < H+i by positivity) hp) hc
      have h := sum_le_sum (s := range n) (fun i _ => e i)
      rw [sum_range_sub'] at h
      have h0 : f 0 ≤ C/H^p := by
        apply (hf _).trans
        rw [Nat.cast_zero,add_zero,pow_succ]
        exact div_le_div_of_nonneg_left hc (by positivity) (le_mul_of_one_le_right
          (by positivity) hH)
      have hg : 0 ≤ g n := by unfold g; positivity
      have eg : g 0 = C/H^p := by simp [g]
      rw [mul_div_assoc]
      linarith
  have sm := summable_of_sum_range_le nn bd
  exact ⟨sm,sm.tsum_le_of_sum_range_le bd⟩

theorem lattice_bound {H C : ℝ} (hH : 1 ≤ H) (hc : 0 ≤ C) {p : ℕ} (hp : 0 < p)
    (f : ℤ → ℝ) (nn : ∀ n, 0 ≤ f n)
    (hf : ∀ n, f n ≤ C/(H+|(n:ℝ)|)^(p+1)) :
    Summable f ∧ ∑' n, f n ≤ 4*C/H^p := by
  obtain ⟨s,b⟩ := side_bound hH hc hp (fun n => f n) (fun _ => nn _) (by
    intro n; simpa using hf n)
  obtain ⟨t,d⟩ := side_bound hH hc hp (fun n => f (-(n+1:ℤ))) (fun _ => nn _) (by
    intro n
    apply (hf _).trans
    simp only [Int.cast_neg, abs_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
      abs_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)]
    have : 0 < H := by linarith
    gcongr; linarith)
  have h := HasSum.of_nat_of_neg_add_one (f := f) s.hasSum t.hasSum
  refine ⟨h.summable, ?_⟩
  rw [h.tsum_eq,show 4*C/H^p = 2*C/H^p + 2*C/H^p by ring]
  exact add_le_add b d

/-- Derivatives through order r on the unit interval. The endpoints of
each lower derivative agree, so all boundary terms cancel. -/
structure Jet (r : ℕ) (C : ℝ) (f : ℕ → ℝ → ℂ) : Prop where
  diff : ∀ i < r, ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (f i) (f (i+1) x) x
  integ : ∀ i < r, IntervalIntegrable (f (i+1)) volume 0 1
  periodic : ∀ i < r, f i 1 = f i 0
  bound : ∀ x ∈ Set.uIoc (0:ℝ) 1, ‖f r x‖ ≤ C

def coeff (f : ℝ → ℂ) (n : ℤ) := fourierCoeffOn zero_lt_one f n

theorem jet_decay {r : ℕ} {C : ℝ} {f : ℕ → ℝ → ℂ} (j : Jet r C f)
    {n : ℤ} (hn : n ≠ 0) : ‖coeff (f 0) n‖ * |(n:ℝ)|^r ≤ C := by
  have step (i : ℕ) (hi : i < r) :
      ‖coeff (f i) n‖ * |(n:ℝ)| ≤ ‖coeff (f (i+1)) n‖ := by
    unfold coeff
    rw [fourierCoeffOn_of_hasDerivAt zero_lt_one hn (j.diff i hi) (j.integ i hi),
      j.periodic i hi,sub_self,mul_zero,Complex.ofReal_one,Complex.ofReal_zero,
      sub_zero,one_mul,zero_sub,norm_mul,norm_neg,norm_div,norm_one,norm_mul,norm_mul,
      norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_I,
      mul_one,Complex.norm_intCast]
    norm_num
    have h : 0 < |(n:ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
    field_simp
    nlinarith [Real.two_le_pi, norm_nonneg (fourierCoeffOn zero_lt_one (f (i+1)) n)]
  have iter (i : ℕ) (hi : i ≤ r) :
      ‖coeff (f 0) n‖ * |(n:ℝ)|^i ≤ ‖coeff (f i) n‖ := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (ih (by omega)) (abs_nonneg _)).trans (step i hi)
  refine (iter r le_rfl).trans ?_
  unfold coeff
  rw [fourierCoeffOn_eq_integral,sub_zero, div_one, one_smul]
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_)
  · simp
  intro x hx
  rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
  exact j.bound x hx

def omitted (K : ℕ) (b : ℤ → ℂ) (n : ℤ) :=
  if n ∈ Icc (-(K:ℤ)) (K:ℤ) then (0:ℂ) else b n

theorem smooth_tail {p K : ℕ} (hp : 0 < p) (hk : 0 < K)
    {C : ℝ} (hc : 0 ≤ C) {f : ℕ → ℝ → ℂ} (j : Jet (p+1) C f) :
    let t := omitted K (coeff (f 0))
    Summable (fun n => ‖t n‖) ∧ ∑' n, ‖t n‖ ≤ 4*(2^(p+1)*C)/(K:ℝ)^p := by
  apply lattice_bound (by exact_mod_cast hk) (by positivity) hp _ (fun _ => norm_nonneg _)
  intro n
  unfold omitted
  split
  · rw [norm_zero]; positivity
  next hn =>
    simp only [mem_Icc] at hn
    have nz : n ≠ 0 := by omega
    have le : (K:ℝ) ≤ |(n:ℝ)| := by
      rw [le_abs]
      rcases le_total 0 n with h|h
      · left; exact_mod_cast (show (K:ℤ) ≤ n by omega)
      · right; exact_mod_cast (show (K:ℤ) ≤ -n by omega)
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ ‖coeff (f 0) n‖ * (2*|(n:ℝ)|)^(p+1) := by gcongr; linarith
      _ = 2^(p+1) * (‖coeff (f 0) n‖ * |(n:ℝ)|^(p+1)) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (jet_decay j nz) (by positivity)

end Chirp
#print axioms Chirp.lattice_bound
#print axioms Chirp.jet_decay
#print axioms Chirp.smooth_tail
