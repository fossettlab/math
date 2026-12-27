import ShapeSecant
import ShapeWeight
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Shape

variable {x : ℝ} {j : ℕ}

/-- Since j(q₀-q) = -xq exactly, the first-order correction to
z(q₀)/z(q) is the quotient of two secants times -x. -/
lemma scale_identity {z : ℝ → ℝ} (hz : z 0 = 0) (hj : 2 ≤ j)
    (hx : x ∈ Ioo (-1:ℝ) 1) (nz : z (point j x) ≠ 0) :
    (j:ℝ) * (z (point j 0) / z (point j x) - 1) =
      -x * secant z (point j x) (point j 0) / secant z 0 (point j x) := by
  have h : j * (point j 0 - point j x) = -x * point j x := by
    linarith [point_mul hj hx,point_mul hj zero_mem]
  have q := (point_mem hj hx).1
  have c : secant z 0 (point j x) = z (point j x) / point j x := by
    rw [secant,if_neg q.ne,hz,sub_zero,sub_zero]
  rw [c,div_sub_one nz,
    ← secant_mul z (point j x) (point j 0)]
  field_simp
  linear_combination (secant z (point j x) (point j 0)) * h

theorem power_limit {z : ℝ → ℝ} (hz : z 0 = 0) (hf : ContDiffAt ℝ 1 z 0)
    (hd : deriv z 0 ≠ 0) (hn : ∀ t ∈ Ioo (0:ℝ) 1, z t ≠ 0) (hx : x ∈ Ioo (-1:ℝ) 1) :
    Tendsto (fun j : ℕ => (z (point j 0) / z (point j x)) ^ j) atTop (𝓝 (Real.exp (-x))) := by
  have t := ((secant_limit hf (point_limit hx) (point_limit zero_mem)).const_mul (-x)).div
    (secant_limit hf tendsto_const_nhds (point_limit hx)) hd
  rw [mul_div_cancel_right₀ _ hd] at t
  have r : Tendsto (fun j : ℕ => (j:ℝ) * (z (point j 0)/z (point j x)-1))
      atTop (𝓝 (-x)) := by
    apply t.congr'
    filter_upwards [eventually_ge_atTop 2] with j hj
    exact (scale_identity hz hj hx (hn _ (point_mem hj hx))).symm
  simpa only [add_sub_cancel] using Real.tendsto_one_add_pow_exp_of_tendsto r

namespace Sweep
variable (S : Sweep)

lemma chord_smooth (u : ℝ) : ContDiffAt ℝ 1 chord u := by
  unfold chord
  fun_prop

lemma scale_smooth {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 1 S.scale u :=
  ((chord_smooth _).comp u ((S.regular _ hu).of_le (by norm_num))).mul (S.gain_smooth hu)

lemma scale_zero : S.scale 0 = 0 := by simp [scale,S.zero,chord]

lemma chord_deriv : HasDerivAt chord (2*Real.pi) 0 := by
  unfold chord
  simpa only [mul_zero,Real.cos_zero,one_mul,mul_one] using
    (((hasDerivAt_id' (0:ℝ)).const_mul Real.pi).sin.const_mul 2)

theorem scale_deriv : deriv S.scale 0 = 2*Real.pi * deriv S.p 0 * S.gain 0 := by
  have h : HasDerivAt chord (2*Real.pi) (S.p 0) := S.zero.symm ▸ chord_deriv
  have d := (h.comp 0 (S.slope left)).mul ((S.gain_smooth left).differentiableAt one_ne_zero).hasDerivAt
  simpa [S.zero,chord] using! d.deriv

lemma scale_deriv_pos : 0 < deriv S.scale 0 := by
  rw [S.scale_deriv]
  exact mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) (S.rising 0 left)) (S.gain_pos left)

lemma ratio_eq (hj : 2 ≤ j) (hx : x ∈ Ioo (-1:ℝ) 1) :
    S.weight (j-1) (S.chart j x) / S.center j =
      S.gain (point j x) / S.gain (point j 0) * (S.scale (point j 0) / S.scale (point j x))^j := by
  have c : S.center j = S.weight (j-1) (S.p (point j 0)) := by simp only [center,point,sub_zero]
  rw [chart,c,S.factor (point_mem hj hx) (by omega),S.factor (point_mem hj zero_mem) (by omega),
    mul_div_mul_comm,← div_pow]
  have a := (norm_pos_iff.mpr (S.nonzero _ left)).ne'
  have d := (S.scale_pos (point_mem hj zero_mem)).ne'
  have e := (S.scale_pos (point_mem hj hx)).ne'
  congr 2
  field_simp

/-- The center uses the actual order-dependent weight. No asymptotic
replacement of that coefficient is made. -/
theorem ratio_limit (hx : x ∈ Ioo (-1:ℝ) 1) :
    Tendsto (fun j : ℕ => S.weight (j-1) (S.chart j x) / S.center j)
      atTop (𝓝 (Real.exp (-x))) := by
  have h := (S.gain_smooth left).continuousAt
  have r := (h.tendsto.comp (point_limit hx)).div (h.tendsto.comp (point_limit zero_mem))
    (S.gain_pos left).ne'
  rw [div_self (S.gain_pos left).ne'] at r
  have u := r.mul (power_limit S.scale_zero (S.scale_smooth left) S.scale_deriv_pos.ne'
    (fun t ht => (S.scale_pos ht).ne') hx)
  rw [one_mul] at u
  apply u.congr'
  filter_upwards [eventually_ge_atTop 2] with j hj
  exact (S.ratio_eq hj hx).symm

end Sweep

end Shape
end Chirp
#print axioms Chirp.Shape.power_limit
#print axioms Chirp.Shape.Sweep.scale_deriv
#print axioms Chirp.Shape.Sweep.ratio_limit
