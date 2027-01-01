import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Calculus.ParametricIntegral
import Nonstationary
open scoped FourierTransform
open Complex Real
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Expansion

def gauss (b : ℂ) (x : ℝ) := Complex.exp (-π * b * x^2)
def weighted (b : ℂ) (f : ℝ → ℂ) := ∫ x, gauss b x * f x

lemma swap {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    ∫ x, 𝓕 f x * g x = ∫ x, f x * 𝓕 g x := by
  have e := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := LinearMap.mul ℝ ℝ) Real.continuous_fourierChar (by fun_prop) hf hg
  simpa only [Real.fourier_real_eq,VectorFourier.fourierIntegral,LinearMap.mul_apply',
    LinearMap.flip_apply,smul_eq_mul,mul_comm] using e

lemma damped {b : ℂ} (hb : 0 < b.re) {f : ℝ → ℂ} (hf : Integrable f) :
    weighted b⁻¹ f = b^(1/2:ℂ) * weighted b (𝓕 f) := by
  have ig : Integrable (gauss b) := by
    have hr : 0 < ((π:ℂ)*b).re := by simp; positivity
    unfold gauss
    simpa [neg_mul] using integrable_cexp_neg_mul_sq hr
  have e := swap ig hf
  have eq : 𝓕 (gauss b) = fun x => 1 / b ^ (1/2:ℂ) * gauss b⁻¹ x := by
    unfold gauss
    simpa only [div_eq_mul_inv] using fourier_gaussian_pi hb
  have hn : b ≠ 0 := by intro h; simp [h] at hb
  have hx : b^(1/2:ℂ) ≠ 0 := by rw [cpow_def_of_ne_zero hn]; exact Complex.exp_ne_zero _
  unfold weighted
  rw [← e,eq]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  field_simp

lemma weighted_lim {b : ℝ → ℂ} {c : ℂ} {f : ℝ → ℂ} (hf : Integrable f)
    (ht : Tendsto b (𝓝[>] 0) (𝓝 c)) (hr : ∀ᶠ t in 𝓝[>] 0, 0 ≤ (b t).re) :
    Tendsto (fun t => weighted (b t) f) (𝓝[>] 0) (𝓝 (weighted c f)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖) _ _ hf.norm
  · filter_upwards with x
    unfold gauss
    exact (((tendsto_const_nhds.mul ht).mul tendsto_const_nhds).cexp).mul tendsto_const_nhds
  · filter_upwards with t
    have h : Continuous (gauss (b t)) := by unfold gauss; fun_prop
    exact h.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · filter_upwards [hr] with t h
    filter_upwards with x
    have k : ‖gauss (b t) x‖ ≤ 1 := by
      rw [gauss,Complex.norm_exp,Real.exp_le_one_iff]
      simp [Complex.mul_re,← Complex.ofReal_pow]
      nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le h) (sq_nonneg x)]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) k

def phaseQuarter := oscillation (π/4)

lemma root (H : ℝ) (hh : 0 < H) :
    (Real.sqrt H:ℂ) * ((H⁻¹:ℝ) * I) ^ (1/2:ℂ) = phaseQuarter := by
  have h := inv_pos.mpr hh
  rw [cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr h.ne') I_ne_zero),
    log_ofReal_mul h I_ne_zero,Complex.log_I,Real.log_inv,
    Real.sqrt_eq_rpow,Complex.ofReal_cpow hh.le,cpow_def_of_ne_zero
      (ofReal_ne_zero.mpr hh.ne'),← Complex.ofReal_log hh.le,← Complex.exp_add]
  unfold phaseQuarter oscillation
  congr 1
  push_cast
  ring

theorem fresnel {f : ℝ → ℂ} (hf : Integrable f) (ht : Integrable (𝓕 f))
    {H : ℝ} (hh : 0 < H) :
    (Real.sqrt H:ℂ) * weighted (-H*I) f =
      phaseQuarter * weighted ((H⁻¹:ℝ)*I) (𝓕 f) := by
  let c : ℂ := (H⁻¹:ℝ)*I
  let b := fun t : ℝ => (t:ℂ)+c
  have nz : c ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr (inv_pos.mpr hh).ne') I_ne_zero
  have br : ∀ᶠ t in 𝓝[>] 0, 0 < (b t).re := by
    filter_upwards [self_mem_nhdsWithin] with t ht'
    simpa [b,c] using (show 0 < t from ht')
  have bc : Tendsto b (𝓝[>] 0) (𝓝 c) := by
    simpa [b] using ((Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).add_const c
  have l := weighted_lim hf (bc.inv₀ nz) (by
    filter_upwards [br] with t h
    rw [Complex.inv_re]; exact div_nonneg h.le (normSq_nonneg _))
  have k := weighted_lim ht bc (br.mono fun _ h => h.le)
  have hc : c ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    right
    simp [c,hh.ne']
  have r := (bc.cpow (tendsto_const_nhds (x := (1/2:ℂ))) hc).mul k
  have e := tendsto_nhds_unique l (r.congr' (br.mono fun _ h => (damped h hf).symm))
  have inv : c⁻¹ = -H*I := by simp [c,mul_comm]
  rw [← inv,e,← mul_assoc]
  unfold c
  rw [root H hh]

lemma gauss_one (t x : ℝ) : ‖gauss (t*I) x‖ = 1 := by
  simp [gauss,Complex.norm_exp,Complex.mul_re,← Complex.ofReal_pow]

lemma phase_error {H : ℝ} (hh : 0 < H) (x : ℝ) :
    ‖gauss ((H⁻¹:ℝ)*I) x - 1‖ ≤ (2*π/H)*x^2 := by
  let z := -(π:ℂ) * ((H⁻¹:ℝ)*I) * x^2
  have e : (2*π/H)*x^2 = 2*‖z‖ := by
    simp [z,abs_of_pos hh,abs_of_pos Real.pi_pos,div_eq_mul_inv]
    ring
  rw [e]
  by_cases h : ‖z‖ ≤ 1
  · exact Complex.norm_exp_sub_one_le h
  apply (norm_sub_le _ _).trans
  rw [gauss_one,norm_one]
  linarith

end Expansion
end Chirp
#print axioms Chirp.Expansion.fresnel
#print axioms Chirp.Expansion.phase_error
