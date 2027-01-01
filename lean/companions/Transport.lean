import Kernel
set_option maxHeartbeats 800000
open MeasureTheory AddCircle Set Module
open scoped InnerProductSpace ContDiff
noncomputable section
namespace Chirp
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

abbrev Spectrum := Lp ℂ 2 (@haarAddCircle 1 inferInstance)

def rotor (Φ : UnitCircle → ℝ) (H : ℝ) (l : ℤ) (x : UnitCircle) :=
  oscillation (2*Real.pi*H*l*Φ x)

variable {Φ : UnitCircle → ℝ} (hm : Measurable Φ) (H : ℝ) (l : ℤ)
include hm in
lemma rot_mem (y : Spectrum) :
    MemLp (fun x => rotor Φ H l x * y x) 2 haarAddCircle := by
  refine (Lp.memLp y).mono ?_ ?_
  · apply AEStronglyMeasurable.mul _ (Lp.aestronglyMeasurable y)
    apply Measurable.aestronglyMeasurable
    unfold rotor oscillation
    fun_prop
  · filter_upwards with x
    simp [rotor,osc_norm]

def rotateSpectrum (hm : Measurable Φ) (H : ℝ) (l : ℤ) : Spectrum →ₗᵢ[ℂ] Spectrum where
  toFun y := (rot_mem hm H l y).toLp _
  map_add' y z := by
    apply Lp.ext
    filter_upwards [(rot_mem hm H l (y+z)).coeFn_toLp,
      Lp.coeFn_add ((rot_mem hm H l y).toLp _) ((rot_mem hm H l z).toLp _),
      (rot_mem hm H l y).coeFn_toLp,(rot_mem hm H l z).coeFn_toLp,Lp.coeFn_add y z]
      with x a b c d e
    simp only [Pi.add_apply] at *
    rw [a,b,c,d,e,mul_add]
  map_smul' c y := by
    apply Lp.ext
    filter_upwards [(rot_mem hm H l (c • y)).coeFn_toLp,
      Lp.coeFn_smul c ((rot_mem hm H l y).toLp _),
      (rot_mem hm H l y).coeFn_toLp,Lp.coeFn_smul c y] with x a b d e
    simp only [Pi.smul_apply, RingHom.id_apply] at *
    rw [a,b,d,e,mul_smul_comm]
  norm_map' y := by
    change ‖(rot_mem hm H l y).toLp _‖ = _
    apply le_antisymm <;> apply Lp.norm_le_norm_of_ae_le <;>
      filter_upwards [(rot_mem hm H l y).coeFn_toLp] with x hx <;>
      rw [hx] <;> simp [rotor,osc_norm]

def transport (hm : Measurable Φ) (H : ℝ) (l : ℤ) : Lattice →ₗᵢ[ℂ] Lattice :=
  fourierBasis.repr.toLinearIsometry.comp
    ((rotateSpectrum hm H l).comp fourierBasis.repr.symm.toLinearIsometry)

theorem transport_symbol (hm : Measurable Φ) (H : ℝ) (l : ℤ) (y : Lattice) :
    inverseSeries (transport hm H l y) =ᵐ[haarAddCircle]
      fun x => rotor Φ H l x * inverseSeries y x := by
  change fourierBasis.repr.symm (fourierBasis.repr (rotateSpectrum hm H l (inverseSeries y))) =ᵐ[_] _
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact (rot_mem hm H l _).coeFn_toLp

def timeMask (S : Set ℤ) : Lattice →ₗ[ℂ] Lattice where
  toFun y := ⟨S.indicator y, (lp.memℓp y).norm.mono (by
    intro i
    by_cases h : i ∈ S <;> simp [h])⟩
  map_add' y z := by
    apply lp.ext
    funext i
    change S.indicator (y+z : Lattice) i = S.indicator y i + S.indicator z i
    by_cases h : i ∈ S <;> simp [h]
  map_smul' c y := by
    apply lp.ext
    funext i
    change S.indicator (c • y : Lattice) i = c • S.indicator y i
    by_cases h : i ∈ S <;> simp [h]

lemma mask_norm (S : Set ℤ) (y : Lattice) : ‖timeMask S y‖ ≤ ‖y‖ := by
  apply lp.norm_mono (by norm_num)
  intro i
  change ‖S.indicator y i‖ ≤ _
  by_cases h : i ∈ S <;> simp [h]

lemma mask_sub (S : Set ℤ) (y : Lattice) : y - timeMask S y = timeMask Sᶜ y := by
  apply lp.ext
  funext i
  change y i - S.indicator y i = Sᶜ.indicator y i
  by_cases h : i ∈ S <;> simp [h]

theorem mask_orthogonal {S T : Set ℤ} (h : Disjoint S T) (x y : Lattice) :
    ⟪timeMask S x,timeMask T y⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum]
  rw [← tsum_zero (β := ℤ) (α := ℂ)]
  apply tsum_congr
  intro i
  change ⟪S.indicator x i,T.indicator y i⟫_ℂ = 0
  by_cases hi : i ∈ S
  · simp [Set.disjoint_left.mp h hi]
  · simp [hi]
end Chirp
#print axioms Chirp.mask_orthogonal
#print axioms Chirp.transport_symbol
