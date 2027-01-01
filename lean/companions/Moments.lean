import Fresnel
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open scoped FourierTransform ContDiff
open Complex Real
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Expansion

lemma ft_bound (f : ℝ → ℂ) (x : ℝ) : ‖𝓕 f x‖ ≤ ∫ y, ‖f y‖ := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply (norm_integral_le_integral_norm _).trans
  simp [Complex.norm_exp]

structure Profile (f : ℝ → ℂ) (M : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  integ : ∀ n : ℕ, Integrable (iteratedDeriv n f)
  mass : (∫ y, ‖f y‖) ≤ M
  fourth : (∫ y, ‖iteratedDeriv 4 f y‖) ≤ M

variable {f : ℝ → ℂ} {M : ℝ}

lemma Profile.int (h : Profile f M) : Integrable f := by simpa using h.integ 0

theorem Profile.moment (h : Profile f M) (x : ℝ) :
    (1+x^2)*‖𝓕 f x‖ ≤ 4*M*(1+x^2)⁻¹ := by
  have b := (ft_bound f x).trans h.mass
  have k := (ft_bound (iteratedDeriv 4 f) x).trans h.fourth
  rw [Real.fourier_iteratedDeriv (N := ⊤) h.smooth (fun i _ => h.integ i) (by simp)] at k
  simp only [norm_smul,norm_pow,norm_mul,Complex.norm_real,norm_I,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,mul_one,Complex.norm_ofNat] at k
  have t : x^4 * ‖𝓕 f x‖ ≤ M := by
    apply le_trans _ k
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [show x^4 = |x|^4 by simp [Even.pow_abs (by decide : Even 4)]]
    exact pow_le_pow_left₀ (abs_nonneg x) (le_mul_of_one_le_left (abs_nonneg _)
      (by linarith [Real.two_le_pi])) _
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (x^2-1)) (norm_nonneg (𝓕 f x))]

lemma Profile.ft_int (h : Profile f M) : Integrable (𝓕 f) := by
  have c : Continuous (𝓕 f) := by
    have e := VectorFourier.fourierIntegral_continuous (L := LinearMap.mul ℝ ℝ)
      Real.continuous_fourierChar (by fun_prop) h.int
    have eq : 𝓕 f = VectorFourier.fourierIntegral Real.fourierChar volume
        (LinearMap.mul ℝ ℝ) f := by
      ext x
      simp [Real.fourier_real_eq,VectorFourier.fourierIntegral]
    rwa [eq]
  apply (integrable_inv_one_add_sq.const_mul (4*M)).mono' c.aestronglyMeasurable
  filter_upwards with x
  exact le_trans (le_mul_of_one_le_left (norm_nonneg _) (by nlinarith [sq_nonneg x])) (h.moment x)

def massConstant (M : ℝ) := ∫ x : ℝ, 4*M*(1+x^2)⁻¹

theorem Profile.stationary (h : Profile f M) {H : ℝ} (hh : 0 < H) :
    ‖(Real.sqrt H:ℂ) * weighted (-H*I) f - phaseQuarter * f 0‖ ≤
      (2*π/H)*massConstant M := by
  have inv : (∫ x, 𝓕 f x) = f 0 := by
    have g := congrFun (h.smooth.continuous.fourierInv_fourier_eq h.int h.ft_int) 0
    simpa [Real.fourierInv_eq] using g
  have hm : Integrable (fun x => gauss ((H⁻¹:ℝ)*I) x * 𝓕 f x) :=
    h.ft_int.bdd_mul (c := 1) (by unfold gauss; apply Continuous.aestronglyMeasurable; fun_prop)
      (Eventually.of_forall fun x => (gauss_one _ x).le)
  rw [fresnel h.int h.ft_int hh,← mul_sub,norm_mul,show ‖phaseQuarter‖ = 1 from osc_norm _,
    one_mul,← inv,weighted,← integral_sub hm h.ft_int,massConstant,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((integrable_inv_one_add_sq.const_mul (4*M)).const_mul _)
  filter_upwards with x
  rw [← sub_one_mul,norm_mul]
  apply (mul_le_mul_of_nonneg_right (phase_error hh x) (norm_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)).trans (h.moment x)) (by positivity)

variable {U : Set ℝ}

theorem successive (hU : IsOpen U) {G : ℕ → ℝ → ℂ}
    (d : ∀ k, ∀ v ∈ U, HasDerivAt (G k) (G (k+1) v) v) (n : ℕ) :
    ∀ v ∈ U, iteratedDeriv n (G 0) v = G n v := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro v hv
    rw [iteratedDeriv_succ]
    exact ((d n v hv).congr_of_eventuallyEq
      (eventually_of_mem (hU.mem_nhds hv) ih)).deriv

theorem parameter {α : Type} [MeasurableSpace α] {μ : Measure α}
    (hU : IsOpen U) (F : ℕ → ℝ → α → ℂ)
    (meas : ∀ k, ∀ v ∈ U, AEStronglyMeasurable (F k v) μ)
    (dom : ∀ k, ∃ W : α → ℝ, Integrable W μ ∧ ∀ v ∈ U, ∀ x, ‖F k v x‖ ≤ W x)
    (diff : ∀ k, ∀ v ∈ U, ∀ x, HasDerivAt (fun w => F k w x) (F (k+1) v x) v)
    (k : ℕ) {v : ℝ} (hv : v ∈ U) :
    iteratedDeriv k (fun w => ∫ x, F 0 w x ∂μ) v = ∫ x, F k v x ∂μ := by
  refine successive hU (G := fun n w => ∫ x, F n w x ∂μ) ?_ k v hv
  intro n w hw
  obtain ⟨W,hi,b⟩ := dom n
  obtain ⟨Y,hj,c⟩ := dom (n+1)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F n) (F' := F (n+1))
    (hU.mem_nhds hw) (eventually_of_mem (hU.mem_nhds hw) (meas n))
    (hi.mono' (meas n w hw) (Eventually.of_forall (b w hw))) (meas _ w hw)
    (Eventually.of_forall fun x y hy => c y hy x) hj
    (Eventually.of_forall fun x y hy => diff n y hy x)).2

def saddle (H : ℝ) (B : ℝ → ℝ → ℂ) (v : ℝ) :=
  (Real.sqrt H:ℂ)*weighted (-H*I) (B v)

theorem uniform_saddle (hU : IsOpen U) (B : ℕ → ℝ → ℝ → ℂ) (A : ℕ → ℝ)
    (hp : ∀ n, ∀ v ∈ U, Profile (B n v) (A n))
    (dom : ∀ n, ∃ W : ℝ → ℝ, Integrable W ∧ ∀ v ∈ U, ∀ x, ‖B n v x‖ ≤ W x)
    (diff : ∀ n, ∀ v ∈ U, ∀ x, HasDerivAt (fun w => B n w x) (B (n+1) v x) v)
    {H : ℝ} (hh : 0 < H) (k : ℕ) {v : ℝ} (hv : v ∈ U) :
    ‖iteratedDeriv k (saddle H (B 0)) v -
      iteratedDeriv k (fun w => phaseQuarter * B 0 w 0) v‖ ≤ 8*π^2*A k/H := by
  let F := fun n w x => (Real.sqrt H:ℂ) * (gauss (-H*I) x * B n w x)
  have eq (n w) : saddle H (B n) w = ∫ x, F n w x := by
    unfold saddle weighted F
    rw [integral_const_mul]
  have e := parameter hU F (μ := volume) (by
    intro n w hw
    have h : Continuous (F n w) := by
      have c := (hp n w hw).smooth.continuous
      unfold F gauss
      fun_prop
    exact h.aestronglyMeasurable) (by
      intro n
      obtain ⟨W,hi,b⟩ := dom n
      refine ⟨_,hi.const_mul (Real.sqrt H),fun w hw x => ?_⟩
      simp only [F,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [← Complex.ofReal_neg,gauss_one,one_mul]
      exact mul_le_mul_of_nonneg_left (b w hw x) (Real.sqrt_nonneg _)) (by
        intro n w hw x
        exact ((diff n w hw x).const_mul _).const_mul _) k hv
  have a := successive hU (G := fun n w => phaseQuarter * B n w 0)
    (fun n w hw => (diff n w hw 0).const_mul _) k v hv
  change iteratedDeriv k (fun w => phaseQuarter * B 0 w 0) v = _ at a
  rw [a,show saddle H (B 0) = _ from funext (eq 0),e,← eq]
  apply ((hp k v hv).stationary hh).trans
  rw [massConstant,integral_const_mul,integral_univ_inv_one_add_sq]
  exact le_of_eq (by ring)

end Expansion
end Chirp
#print axioms Chirp.Expansion.Profile.moment
#print axioms Chirp.Expansion.Profile.stationary
#print axioms Chirp.Expansion.parameter
#print axioms Chirp.Expansion.uniform_saddle
