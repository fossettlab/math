import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Section 4.1. Boundary approximation by rational functions. -/
namespace Stationary
noncomputable section
open Finset
open scoped ComplexConjugate

def poly (d : ℕ) (p : ℕ → ℂ) (z : ℂ) := ∑ i ∈ range d, p i * z^i

variable {d : ℕ} {ω : ℂ}

theorem diagonal (hw : IsPrimitiveRoot ω d) {z : ℂ} (hz : ‖z‖ = 1)
    {i j : ℕ} (hi : i < d) (hj : j < d) :
    ∑ t ∈ range d, (z * ω^t)^i * conj ((z * ω^t)^j) =
      if i = j then (d : ℂ) else 0 := by
  have hω := hw.norm'_eq_one (by omega)
  split_ifs with e
  · subst j
    simp only [Complex.mul_conj', norm_pow, norm_mul, hz, hω]
    simp
  let r := ω^i * conj (ω^j)
  have hr : r ≠ 1 := by
    intro he
    apply e
    apply hw.pow_inj hi hj
    calc
      ω^i = ω^i * (conj (ω^j) * ω^j) := by rw [Complex.conj_mul', norm_pow, hω]; simp
      _ = ω^j := by rw [← mul_assoc, show ω^i * conj (ω^j) = 1 from he, one_mul]
  have hpow : r^d = 1 := by
    unfold r
    rw [mul_pow, ← map_pow, pow_right_comm ω i d, pow_right_comm ω j d, hw.pow_eq_one]
    simp
  have zero : ∑ t ∈ range d, r^t = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hr)
    rw [geom_sum_mul, hpow, sub_self, zero_mul]
  calc
    _ = z^i * conj (z^j) * ∑ t ∈ range d, r^t := by
      rw [mul_sum]
      refine sum_congr rfl fun t _ => ?_
      unfold r
      rw [mul_pow, mul_pow z, map_mul, mul_pow, ← map_pow,
        pow_right_comm ω i t, pow_right_comm ω j t]
      ring
    _ = 0 := by rw [zero, mul_zero]

theorem average (hw : IsPrimitiveRoot ω d) (p q : ℕ → ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    ∑ t ∈ range d, poly d p (z * ω^t) * conj (poly d q (z * ω^t)) =
      ∑ i ∈ range d, p i * conj (q i) * d := by
  simp only [poly, map_sum, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  calc
    _ = ∑ j ∈ range d, p i * conj (q j) *
        (∑ t ∈ range d, (z * ω^t)^i * conj ((z * ω^t)^j)) := by
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [map_mul]
      ring
    _ = _ := by
      rw [sum_eq_single_of_mem i hi]
      · rw [diagonal hw hz (mem_range.mp hi) (mem_range.mp hi), if_pos rfl]
      intro j hj ne
      rw [diagonal hw hz (mem_range.mp hi) (mem_range.mp hj), if_neg ne.symm, mul_zero]

/-- For any response f, a degree < d rational approximant at tolerance τ
yields a single disk of radius τ containing the entire original curve. -/
theorem disk (hd : 0 < d) (p q : ℕ → ℂ) (f : ℂ → ℂ) (τ : ℝ)
    (nz : ∀ z : ℂ, ‖z‖ = 1 → poly d q z ≠ 0)
    (ok : ∀ z : ℂ, ‖z‖ = 1 →
      ‖f (z^d) * poly d q z - poly d p z‖ ≤ τ * ‖poly d q z‖) :
    ∃ c : ℂ, ∀ w : ℂ, ‖w‖ = 1 → ‖f w - c‖ ≤ τ := by
  let ω := Complex.exp (2 * ↑Real.pi * Complex.I / d)
  have hw : IsPrimitiveRoot ω d := Complex.isPrimitiveRoot_exp d hd.ne'
  have unit : ∀ z : ℂ, ‖z‖ = 1 → ∀ t : ℕ, ‖z * ω^t‖ = 1 := by
    intro z hz t
    simp [norm_pow, hw.norm'_eq_one hd.ne', hz]
  let D := ∑ i ∈ range d, q i * conj (q i) * d
  let N := ∑ i ∈ range d, p i * conj (q i) * d
  have mass : ∀ z : ℂ, ‖z‖ = 1 →
      ‖D‖ = ∑ t ∈ range d, ‖poly d q (z * ω^t)‖^2 := by
    intro z hz
    unfold D
    rw [← average hw q q hz]
    simp only [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
      Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _))
  have pos : 0 < ‖D‖ := by
    rw [mass 1 norm_one]
    exact sum_pos (fun t _ => pow_pos (norm_pos_iff.mpr (nz _ (unit 1 norm_one t))) _)
      (nonempty_range_iff.mpr hd.ne')
  refine ⟨N/D, fun w h => ?_⟩
  let z := Complex.exp (Complex.log w / d)
  have hz : z ^ d = w := by
    unfold z
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast hd.ne' : (d : ℂ) ≠ 0)]
    exact Complex.exp_log (norm_ne_zero_iff.mp (by rw [h]; norm_num))
  have hz' : ‖z‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg z) hd.ne').mp
    (by rw [← norm_pow, hz, h])
  apply le_of_mul_le_mul_right _ pos
  rw [← norm_mul, sub_mul, div_mul_cancel₀ _ (norm_pos_iff.mp pos), mass z hz']
  unfold D N
  rw [← average hw q q hz', ← average hw p q hz', mul_sum, ← sum_sub_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
  have a := ok _ (unit z hz' t)
  rw [mul_pow, pow_right_comm ω t d, hw.pow_eq_one, one_pow, mul_one, hz] at a
  rw [← mul_assoc, ← sub_mul, norm_mul, Complex.norm_conj, sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right a (norm_nonneg _)

def twoTap (z : ℂ) := (Real.sqrt 33 : ℂ) * z + 8 * z^3

theorem degree_lower (hd : 0 < d) (p q : ℕ → ℂ)
    (nz : ∀ z : ℂ, ‖z‖ = 1 → poly d q z ≠ 0)
    (ok : ∀ z : ℂ, ‖z‖ = 1 →
      ‖twoTap (z^d) * poly d q z - poly d p z‖ ≤ 13 * ‖poly d q z‖) : False := by
  obtain ⟨c,hc⟩ := disk hd p q twoTap 13 nz ok
  have h := (norm_sub_le (twoTap 1 - c) (twoTap (-1) - c)).trans
    (add_le_add (hc 1 norm_one) (hc (-1) (by simp)))
  rw [sub_sub_sub_cancel_right, show twoTap 1 - twoTap (-1) =
    ((2 * Real.sqrt 33 + 16 : ℝ) : ℂ) by unfold twoTap; push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs] at h
  have := (le_abs_self _).trans h
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 33), Real.sqrt_nonneg 33]

theorem common_cubic (t : ℝ) :
    let M := fun p q : ℝ => ( !![p,q,8; q,8,0; 8,0,0] : Matrix (Fin 3) (Fin 3) ℝ)
    let P := fun p q => (t • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      (M p q).transpose * M p q).det
    P (Real.sqrt 33) 0 = t^3 - 225*t^2 + 14400*t - 262144 ∧
      P 1 4 = t^3 - 225*t^2 + 14400*t - 262144 := by
  simp [Matrix.det_fin_three, Matrix.mul_apply, Fin.sum_univ_succ]
  constructor
  · linear_combination (4096 - 64*t) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 33)
  · ring

#print axioms common_cubic
#print axioms degree_lower
#print axioms disk
end
end Stationary
