import Localization
open MeasureTheory AddCircle
noncomputable section
namespace Chirp
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

lemma column_at (b : ℤ → ℂ) (hb : Summable fun l => ‖b l‖) (s n : ℤ) :
    column b s n = b (n-s) := by
  have sm : Summable fun l => b l • impulse (s+l) := by
    apply Summable.of_norm_bounded hb
    intro l
    rw [norm_smul,impulse,lp.norm_single (by norm_num),norm_one,mul_one]
  let E : Lattice →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n
  change E (∑' l, b l • impulse (s+l)) = _
  rw [E.map_tsum sm, tsum_eq_single (n-s)]
  · change (b (n-s) • impulse (s+(n-s))) n = _
    simp [impulse,lp.single_apply]
  · intro l hl
    change (b l • impulse (s+l)) n = _
    simp [impulse,lp.single_apply,show n ≠ s+l by omega]

abbrev UnitCircle := AddCircle (1:ℝ)
def inverseSeries (y : Lattice) : Lp ℂ 2 (@haarAddCircle 1 inferInstance) :=
  fourierBasis.repr.symm y

theorem column_series (d : C(UnitCircle,ℂ)) (hb : Summable fun l => ‖fourierCoeff d l‖)
    (s : ℤ) : inverseSeries (column (fourierCoeff d) s) =ᵐ[haarAddCircle]
      fun x => d x * fourier s x := by
  let g := d * fourier s
  have eq : column (fourierCoeff d) s =
      fourierBasis.repr (ContinuousMap.toLp 2 haarAddCircle ℂ g) := by
    apply lp.ext
    funext n
    rw [column_at _ hb, fourierBasis_repr, fourierCoeff_toLp]
    unfold fourierCoeff
    apply integral_congr_ae
    filter_upwards with x
    simp only [g, ContinuousMap.mul_apply, smul_eq_mul, show -(n-s) = -n+s by ring, fourier_add]
    ring
  rw [eq, inverseSeries, LinearIsometryEquiv.symm_apply_apply]
  exact ContinuousMap.coeFn_toLp _ g

theorem transport_kernel (d : C(UnitCircle,ℂ)) (hb : Summable fun l => ‖fourierCoeff d l‖)
    (T : Lattice →ₗᵢ[ℂ] Lattice) (m : UnitCircle → ℂ)
    (symbol : ∀ y, inverseSeries (T y) =ᵐ[haarAddCircle] fun x => m x * inverseSeries y x)
    (s n : ℤ) :
    T (column (fourierCoeff d) s) n =
      ∫ x in (0:ℝ)..1, @fourier 1 (-(n-s)) x * (m x * d x) := by
  let y := column (fourierCoeff d) s
  have rep : T y n = fourierCoeff (inverseSeries (T y)) n := by
    rw [← fourierBasis_repr, inverseSeries, LinearIsometryEquiv.apply_symm_apply]
  rw [rep]
  trans fourierCoeff (fun x => m x * d x) (n-s)
  · unfold fourierCoeff
    apply integral_congr_ae
    filter_upwards [symbol y,column_series d hb s] with x h k
    change inverseSeries y x = _ at k
    rw [h,k]
    simp only [smul_eq_mul,show -(n-s) = -n+s by ring, fourier_add]
    ring
  · rw [fourierCoeff_eq_intervalIntegral _ _ 0]
    simp [smul_eq_mul]


theorem band_kernel (d : C(UnitCircle,ℂ)) (hb : Summable fun l => ‖fourierCoeff d l‖)
    (T : Lattice →ₗᵢ[ℂ] Lattice) (m : UnitCircle → ℂ)
    (symbol : ∀ y, inverseSeries (T y) =ᵐ[haarAddCircle] fun x => m x * inverseSeries y x)
    (s n : ℤ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb' : b ≤ 1)
    (u φ : ℝ → ℝ)
    (support : ∀ x ∈ Set.Ioc (0:ℝ) 1, x ∉ Set.Ioc a b → d x = 0)
    (wave : ∀ x ∈ Set.Ioc a b, @fourier 1 (-(n-s)) x * (m x * d x) =
      (u x : ℂ) * oscillation (φ x)) :
    T (column (fourierCoeff d) s) n = integralWave a b u φ := by
  rw [transport_kernel d hb T m symbol, integralWave, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le hab]
  trans ∫ x in Set.Ioc (0:ℝ) 1, (Set.Ioc a b).indicator
    (fun z => (u z : ℂ) * oscillation (φ z)) x
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    by_cases h : x ∈ Set.Ioc a b
    · rw [Set.indicator_of_mem h]; exact wave x h
    · simp only [Set.indicator_of_notMem h, support x hx h, mul_zero, mul_zero]
  · rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right
      (Set.Ioc_subset_Ioc ha hb')]

end Chirp
#print axioms Chirp.band_kernel
#print axioms Chirp.column_series
#print axioms Chirp.transport_kernel
