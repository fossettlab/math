import ReturnTail
import QuadraticA2

open scoped ContDiff
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Expansion

open scoped Classical
variable {α r a b : ℝ} {H k : ℕ} {c : ℝ → ℂ}

lemma lag_orthogonal (n : ℕ) (l : ℤ) :
    (∫ v in Ioc (0:ℝ) 1, tone v ^ n * oscillation (2*Real.pi*l*v)) =
      if (n:ℤ) = l then (1:ℂ) else 0 := by
  let z := ((l-(n:ℤ) : ℤ):ℂ) * (2 * Real.pi * Complex.I)
  have e (v : ℝ) : tone v ^ n * oscillation (2*Real.pi*l*v) = Complex.exp (z*v) := by
    rw [tone_pow,← osc_mul,oscillation]
    congr 1
    unfold z
    push_cast
    ring
  simp_rw [e]
  by_cases h : (n:ℤ) = l
  · subst l
    simp [z]
  have hn : ((l-(n:ℤ) : ℤ):ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (Ne.symm h)
  have hz : z ≠ 0 := mul_ne_zero hn (mul_ne_zero
    (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  rw [if_neg h,← intervalIntegral.integral_of_le zero_le_one,integral_exp_mul_complex hz]
  have ez : Complex.exp z = 1 := Complex.exp_int_mul_two_pi_mul_I _
  simp [ez]

/-- Recovering the finite convolution coefficients from the multiplier also
checks the Fourier sign, including negative and out-of-support indices. -/
theorem chirp_lagCoeff (ha : 0 < α) (hr : α < r) (hh : 0 < H) (l : ℤ) :
    lagCoeff (chirpSymbol (taper ha hr) α H) l = chirpCoefficient (taper ha hr) α H l := by
  obtain ⟨M,hm⟩ := exists_nat_gt (extraRadius α r*H)
  let d := chirpCoefficient (taper ha hr) α H
  have eq : lagCoeff (chirpSymbol (taper ha hr) α H) l =
      ∑ n ∈ Finset.range M, d n * (if (n:ℤ) = l then 1 else 0) := by
    unfold lagCoeff
    simp_rw [chirp_finite ha hr hh hm,Finset.sum_mul,mul_assoc (chirpCoefficient _ _ _ _)]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro n _
      rw [integral_const_mul,lag_orthogonal]
    intro n _
    apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
    apply ContinuousOn.integrableOn_Icc
    unfold tone oscillation
    fun_prop
  rw [eq]
  by_cases h : 0 ≤ l
  · have hl := Int.toNat_of_nonneg h
    by_cases hm' : l.toNat < M
    · rw [Finset.sum_eq_single_of_mem l.toNat (Finset.mem_range.mpr hm')]
      · simp [hl,d]
      intro n _ hne
      rw [if_neg (by omega),mul_zero]
    · have gt : extraRadius α r*H < (l.toNat:ℝ) :=
        hm.trans_le (by exact_mod_cast not_lt.mp hm')
      have zero := chirp_support ha hr hh _ gt
      rw [hl] at zero
      rw [zero]
      apply Finset.sum_eq_zero
      intro n hn
      have := Finset.mem_range.mp hn
      rw [if_neg (by omega),mul_zero]
  rw [chirpCoefficient,if_pos (by omega)]
  apply Finset.sum_eq_zero
  intro n _
  rw [if_neg (by omega),mul_zero]

/-- Read the compression of F at auxiliary index H-d, undoing the same
unit phase as in chirp_cut. Only d > 0 enters the sampled matrix. -/
def readLag (α : ℝ) (H : ℕ) (F : ℝ → ℂ) (d : ℕ) : ℂ :=
  (modulation α H d)⁻¹ * lagCoeff F ((H:ℤ)-d)

lemma readLag_chirp (ha : 0 < α) (hr : α < r) (hh : 0 < H) {d : ℕ} (hd : 0 < d) :
    readLag α H (chirpSymbol (taper ha hr) α H) d = chirpTap α H d := by
  rw [readLag,chirp_lagCoeff ha hr hh,chirpCoefficient]
  by_cases h : H < d
  · rw [if_pos (by omega),mul_zero,chirpTap,if_neg (fun m => h.not_ge m.2)]
  have ne : modulation α H d ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [modulation_unit]; exact one_ne_zero)
  rw [if_neg (by omega),if_pos (by omega),show H-((H:ℤ)-d).toNat = d by omega,
    inv_mul_cancel_left₀ ne]

theorem sharp_compression (ha : 0 < α) (hr : α < r) (hh : 0 < H) :
    sampled H (readLag α H (chirpSymbol (taper ha hr) α H)) = sampled H (chirpTap α H) := by
  unfold sampled
  congr 1
  ext i s
  exact readLag_chirp ha hr hh (Nat.succ_pos _)

def returnScale (H k : ℕ) : ℂ := ((1/Real.sqrt H:ℝ):ℂ)^(k+1)

def correctedSymbol (χ : ℝ → ℂ) (α : ℝ) (k : ℕ) (c : ℝ → ℂ) (H : ℕ) (v : ℝ) :=
  chirpSymbol χ α H v + returnScale H k * returnSymbol α k c H v

def correctedTap (α : ℝ) (k : ℕ) (c : ℝ → ℂ) (H d : ℕ) :=
  let l := (H:ℤ)-d
  chirpTap α H d + (modulation α H d)⁻¹ * (returnScale H k *
    if keepLag H k l then lagCoeff (returnSymbol α k c H) l else 0)

theorem corrected_pad (α : ℝ) (k : ℕ) (c : ℝ → ℂ) (H d : ℕ)
    (hd : 2*H < d) : correctedTap α k c H d = 0 := by
  have hk : ¬ keepLag H k ((H:ℤ)-d) := fun m => by have := m.1; omega
  simp only [correctedTap,chirpTap,if_neg hk,if_neg (show ¬ (0 < d ∧ d ≤ H) by omega),
    mul_zero,add_zero]

namespace ReturnBand
variable (D : ReturnBand α k c a b)

include D

lemma coeff_add (hr : α < r) (hh : 0 < H) (l : ℤ) :
    lagCoeff (correctedSymbol (taper D.pos hr) α k c H) l =
    lagCoeff (chirpSymbol (taper D.pos hr) α H) l +
      returnScale H k * lagCoeff (returnSymbol α k c H) l := by
  have i : Continuous (chirpSymbol (taper D.pos hr) α H) := by
    obtain ⟨M,hm⟩ := exists_nat_gt (extraRadius α r*H)
    rw [funext (chirp_finite D.pos hr hh hm)]
    unfold tone oscillation
    fun_prop
  have j : Continuous (returnSymbol α k c H) := by
    rw [funext (D.phase H)]
    have := D.smooth.continuous
    unfold quadratic oscillation
    fun_prop
  have w : Continuous (fun x : ℝ => oscillation (2*Real.pi*l*x)) := by unfold oscillation; fun_prop
  unfold lagCoeff correctedSymbol
  simp_rw [add_mul,mul_assoc (returnScale H k)]
  rw [integral_add,integral_const_mul]
  · exact ((i.mul w).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · exact (((j.mul w).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self).const_mul _

lemma lag_error (hr : α < r) (hh : 0 < H) {d : ℕ} (hd : 0 < d) :
    readLag α H (correctedSymbol (taper D.pos hr) α k c H) d - correctedTap α k c H d =
    (modulation α H d)⁻¹ * (returnScale H k * discarded α k c H ((H:ℤ)-d)) := by
  have e := readLag_chirp D.pos hr hh hd
  unfold readLag at e ⊢
  rw [D.coeff_add hr hh,mul_add,e]
  simp only [correctedTap,discarded]
  split_ifs <;> ring

/-- Compression of the full corrected multiplier differs from the physical
cut by arbitrarily high inverse powers. Two extra integrations absorb the
coarse (2H)² finite-matrix bound, including the rows with d > 2H. -/
theorem corrected_compression (hr : α < r) (P : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 0 < H → ∀ x : Window H,
      ‖sampled H (readLag α H (correctedSymbol (taper D.pos hr) α k c H)) x -
        sampled H (correctedTap α k c H) x‖ ≤ C/(H:ℝ)^P * ‖x‖ := by
  obtain ⟨C,hc,bd⟩ := D.omitted_bound (P+2)
  refine ⟨4*C,by positivity,?_⟩
  intro M hm x
  let h := readLag α M (correctedSymbol (taper D.pos hr) α k c M)
  let g := correctedTap α k c M
  have mp : (0:ℝ) < M := by exact_mod_cast hm
  have sc : ‖returnScale M k‖ ≤ 1 := by
    have e : 1 ≤ Real.sqrt M := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_le_of_lt hm)
    rw [returnScale,norm_pow,Complex.norm_of_nonneg (by positivity : 0 ≤ 1/Real.sqrt M)]
    exact pow_le_one₀ (by positivity) ((div_le_one (by linarith)).mpr e)
  have err (d : ℕ) (hd : 0 < d) : ‖(h-g) d‖ ≤ C/(M:ℝ)^(P+2) := by
    rw [Pi.sub_apply,D.lag_error hr hm hd,norm_mul,norm_inv,modulation_unit,inv_one,one_mul,
      norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) sc).trans (by
      unfold discarded
      split
      · rw [norm_zero]; positivity
      · apply (bd M hm _ ‹_›).trans
        gcongr
        exact le_add_of_nonneg_right (abs_nonneg _))
  have diff : sampled M h x - sampled M g x = sampled M (h-g) x := by
    ext i
    change (∑ s : Fin (2*M), h (i.rev.val+s.val+1) * x s) -
      (∑ s : Fin (2*M), g (i.rev.val+s.val+1) * x s) =
      ∑ s : Fin (2*M), (h-g) (i.rev.val+s.val+1) * x s
    simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  rw [diff]
  apply (sampled_uniform M (h-g) (by positivity) err x).trans_eq
  rw [pow_add]
  field_simp
  ring

theorem corrected_growth (hr : α < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 0 < H → ∀ v : ℝ,
      ‖correctedSymbol (taper D.pos hr) α k c H v‖ ≤ C*Real.sqrt H := by
  obtain ⟨M,bound⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    D.smooth.continuous.continuousOn
  have h : 0 < extraRadius α r := zero_lt_one.trans (radius_gt D.pos hr)
  refine ⟨extraRadius α r+1+max M 0,by positivity,?_⟩
  intro M' hm v
  have e : ‖c v‖ ≤ max M 0 := by
    by_cases hv : v ∈ Icc a b
    · exact (bound v hv).trans (le_max_left _ _)
    rw [D.supp v hv,norm_zero]
    exact le_max_right _ _
  rw [correctedSymbol,returnSymbol,← mul_assoc,returnScale]
  exact corrected_global D.pos hr hm (k+1) k v e

/-- Adding the exact return term on both sides preserves the A.2 error. -/
theorem corrected_A2 {s t u : ℝ} (hs : 0 < s) (ht : t < α)
    (hr : α < r) (hr' : r < 1) (hu : u < 1) :
    let B : SaddleBand α s t := ⟨D.pos,hs,ht⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 0 < H → ∀ v ∈ openBands α s t r u,
      ‖correctedSymbol (taper D.pos hr) α k c H v -
        (sweepUnit α H v * forwardFactor B H v + chirpEndpoint α H (k+2) v +
          returnScale H k * returnSymbol α k c H v)‖ ≤ C*(1/Real.sqrt H)^(k+2) := by
  intro B
  obtain ⟨C,hc,bd⟩ := (quadratic_A2 D.pos hs ht hr hr' hu).2.2.2 (k+1)
  refine ⟨C,hc,?_⟩
  intro M hm v hv
  rw [correctedSymbol,add_sub_add_right_eq_sub]
  exact bd M hm v hv

end ReturnBand

end Expansion
end Chirp
#print axioms Chirp.Expansion.chirp_lagCoeff
#print axioms Chirp.Expansion.sharp_compression
#print axioms Chirp.Expansion.corrected_pad
#print axioms Chirp.Expansion.ReturnBand.lag_error
#print axioms Chirp.Expansion.ReturnBand.corrected_compression
#print axioms Chirp.Expansion.ReturnBand.corrected_growth
#print axioms Chirp.Expansion.ReturnBand.corrected_A2
