import MaskLags

open MeasureTheory Set Filter Topology Module
open scoped ContDiff Classical
noncomputable section
namespace Chirp
namespace Correction
open Expansion Rect AddCircle
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

/-- The entire finite impulse response, with monomials in the lattice
synthesis convention. Its value at z is the transfer at frequency -z. -/
def transfer (M : ℕ) (h : ℕ → ℂ) : C(UnitCircle,ℂ) :=
  ∑ d ∈ Finset.range (M+1), h d • fourier (d:ℤ)

def fir (M : ℕ) (h : ℕ → ℂ) := (Multiplier.circle (transfer M h)).action

variable (M : ℕ) (h g : ℕ → ℂ) (x : Lattice)

theorem transfer_apply (z : UnitCircle) :
    transfer M h z = ∑ d ∈ Finset.range (M+1), h d * fourier (d:ℤ) z := by
  simp only [transfer,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]

lemma inverse_at (n : ℤ) : x n = fourierCoeff (inverseSeries x) n := by
  rw [← fourierBasis_repr,inverseSeries,LinearIsometryEquiv.apply_symm_apply]

lemma weighted_integrable (n : ℤ) :
    Integrable (fun z => fourier n z * inverseSeries x z) haarAddCircle :=
  ((Lp.memLp (inverseSeries x)).integrable (by norm_num)).bdd_mul
    (@fourier 1 n).continuous.aestronglyMeasurable
    (Eventually.of_forall fun z => (unit_fourier n z).le)

/-- This is convolution on the full two-sided lattice, for every input
and every time. No finite section of the input is assumed. -/
theorem fir_apply (n : ℤ) :
    fir M h x n = ∑ d ∈ Finset.range (M+1), h d * x (n-d) := by
  let f := fun (d : ℕ) (z : UnitCircle) => h d * (fourier (-(n-d:ℤ)) z * inverseSeries x z)
  rw [inverse_at]
  trans ∫ z, ∑ d ∈ Finset.range (M+1), f d z ∂haarAddCircle
  · unfold fourierCoeff
    apply integral_congr_ae
    filter_upwards [(Multiplier.circle (transfer M h)).symbol x] with z e
    change inverseSeries (fir M h x) z = transfer M h z * inverseSeries x z at e
    rw [e,smul_eq_mul,transfer_apply,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    unfold f
    rw [show -(n-d:ℤ) = -n+d by ring,fourier_add]
    ring
  rw [integral_finsetSum _ (show ∀ d ∈ Finset.range (M+1), Integrable (f d) haarAddCircle
      from fun d _ => (weighted_integrable x (-(n-d:ℤ))).const_mul (h d))]
  apply Finset.sum_congr rfl
  intro d _
  rw [inverse_at x]
  simp only [f,integral_const_mul,fourierCoeff,smul_eq_mul]

theorem fir_sub : fir M h x - fir M g x = fir M (h-g) x := by
  apply lp.ext
  funext n
  simp only [lp.coeFn_sub,Pi.sub_apply,fir_apply,sub_mul,Finset.sum_sub_distrib]

theorem fir_gain {B : ℝ} (u : ∀ z, ‖transfer M h z‖ ≤ B) :
    ‖fir M h x‖ ≤ B * ‖x‖ :=
  (Multiplier.circle (transfer M h)).gain u x

end Correction
end Chirp
#print axioms Chirp.Correction.transfer_apply
#print axioms Chirp.Correction.fir_apply
#print axioms Chirp.Correction.fir_sub
#print axioms Chirp.Correction.fir_gain
