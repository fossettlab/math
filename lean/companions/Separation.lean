import Sweep
import CrossGram
open MeasureTheory AddCircle Set Module
open scoped InnerProductSpace ContDiff
noncomputable section
namespace Chirp
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

namespace SweepBand
variable {Φ : UnitCircle → ℝ} (D : SweepBand Φ)
def live := {x : UnitCircle | D.d x ≠ 0}

lemma measurable : MeasurableSet D.live :=
  (isOpen_ne_fun D.d.continuous continuous_const).measurableSet

def filterBand (y : Lattice) : Lattice :=
  fourierBasis.repr (((Lp.memLp (inverseSeries y)).indicator D.measurable).toLp _)

lemma filter_eq (y : Lattice) : inverseSeries (D.filterBand y) =ᵐ[haarAddCircle]
    D.live.indicator (inverseSeries y) := by
  unfold filterBand inverseSeries
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact MemLp.coeFn_toLp _

lemma filter_norm (y : Lattice) : ‖D.filterBand y‖ ≤ ‖y‖ := by
  rw [← (@fourierBasis 1 inferInstance).repr.symm.norm_map (D.filterBand y),← (@fourierBasis 1 inferInstance).repr.symm.norm_map y]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [D.filter_eq y] with x h
  change ‖inverseSeries _ x‖ ≤ ‖inverseSeries _ x‖
  rw [h]
  by_cases hx : x ∈ D.live <;> simp [hx]

theorem filter_orthogonal (E : SweepBand Φ) (sep : Disjoint D.live E.live) (x y : Lattice) :
    ⟪D.filterBand x,E.filterBand y⟫_ℂ = 0 := by
  rw [← (@fourierBasis 1 inferInstance).repr.symm.inner_map_map,MeasureTheory.L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [D.filter_eq x,E.filter_eq y] with z h k
  change ⟪inverseSeries (D.filterBand x) z,inverseSeries (E.filterBand y) z⟫_ℂ = 0
  rw [h,k]
  by_cases hz : z ∈ D.live
  · simp [Set.disjoint_left.mp sep hz]
  · simp [hz]

def Supported (y : Lattice) := ∀ᵐ x ∂haarAddCircle, x ∉ D.live → inverseSeries y x = 0

lemma best (y z : Lattice) (hz : D.Supported z) :
    ‖y-D.filterBand y‖ ≤ ‖y-z‖ := by
  rw [← (@fourierBasis 1 inferInstance).repr.symm.norm_map,← (@fourierBasis 1 inferInstance).repr.symm.norm_map (y-z),
    map_sub,map_sub]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (inverseSeries y) (inverseSeries (D.filterBand y)),
    Lp.coeFn_sub (inverseSeries y) (inverseSeries z),D.filter_eq y,hz] with x h k e f
  change ‖(inverseSeries y - inverseSeries (D.filterBand y)) x‖ ≤
    ‖(inverseSeries y - inverseSeries z) x‖
  rw [h,k,Pi.sub_apply,Pi.sub_apply,e]
  by_cases hx : x ∈ D.live
  · simp [hx]
  · simp [hx,f hx]

variable {N : ℕ} [NeZero N] {J : Finset (ZMod N)}
lemma support_conv (hm : Measurable Φ) (H : ℝ) (l a : ℤ) (x : Amplitudes J) :
    D.Supported (transport hm H l (convPacket a (fourierCoeff D.d) x)) := by
  rw [conv_columns _ _ D.absolute,map_sum]
  apply Finset.sum_induction _ D.Supported
  · intro y z hy hz
    unfold Supported inverseSeries at *
    rw [map_add]
    filter_upwards [hy,hz,Lp.coeFn_add (inverseSeries y) (inverseSeries z)] with t i j h ht
    erw [h,Pi.add_apply,i ht,j ht,add_zero]
  · unfold Supported inverseSeries
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 haarAddCircle] with t h _
    exact h
  · intro s _
    rw [map_smul]
    unfold Supported inverseSeries
    rw [map_smul]
    let y := column (fourierCoeff D.d) s
    filter_upwards [Lp.coeFn_smul (synth a 0 x s) (inverseSeries (transport hm H l y)),
      transport_symbol hm H l y,column_series D.d D.absolute s] with t h i j ht
    have he : D.d t = 0 := by simpa [live] using ht
    change inverseSeries y t = _ at j
    erw [h,Pi.smul_apply,i,j,he,zero_mul,mul_zero,smul_zero]


theorem frequency (hm : Measurable Φ) {p : ℕ} (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, ∀ K : ℕ, 0 < K → ∀ l a : ℤ,
    ∀ {N : ℕ} [NeZero N] (J : Finset (ZMod N)), (∀ j : J, D.d (freq j.val) = 1) →
    Localized (packetMap hm H l a J) D.filterBand K (allowance K (2*p) C) := by
  obtain ⟨C,hc,f,j,e⟩ := D.jet (2*p+1)
  refine ⟨C,hc,?_⟩
  intro H K hk l a M inst J nodes
  obtain ⟨R,r,h⟩ := frequency_localization a D.d (by omega) hk hc j e J nodes (transport hm H l)
  exact ⟨R,r,fun x hx => (D.best _ _ (D.support_conv hm H l a x)).trans (h x hx)⟩

end SweepBand
#print axioms Chirp.SweepBand.frequency
end Chirp
#print axioms Chirp.SweepBand.filter_orthogonal
