import MaskSupport
import SectionThree
import CountDensity

open MeasureTheory Set Filter Topology Module
open scoped ContDiff Classical
noncomputable section
namespace Chirp
namespace Correction
open Expansion Rect Paths Counts
variable {α b δ ν η v l u : ℝ} {k H : ℕ}

lemma weight_smooth (α : ℝ) (k : ℕ) (hv : v ∈ Ioo (0:ℝ) 1) :
    ContDiffAt ℝ ∞ (W α k) v :=
  contDiffAt_const.div (by unfold Chirp.wave; fun_prop :
    ContDiffAt ℝ ∞ (Chirp.wave k) v) (wave_pos k hv).ne'

/-- The inactive one-position case uses denominator one, including where
the leading gain vanishes. -/
lemma coefficient_smooth (hv : v ∈ Ioo (0:ℝ) 1) (br : v ≠ α) :
    ContDiffAt ℝ ∞ (Paths.coefficient α k) v := by
  have d := endpointLead_smooth hv
  have f : ContDiffAt ℝ ∞ (fun x => endpointLead x *
      (-endpointLead x * (leadingGain α v)⁻¹)^k) v :=
    d.mul ((d.neg.mul contDiffAt_const).pow k)
  apply f.congr_of_eventuallyEq
  have h : leadingGain α =ᶠ[𝓝 v] fun _ => leadingGain α v := bandGain_local br _
  filter_upwards [h] with x hx
  rw [Paths.coefficient,pivot,hx,div_eq_mul_inv]

namespace Design
variable (D : Design α k b δ)

def fraction (v : ℝ) := D.zeta v * theta b δ (W α k v)

/-- Multiply the signed coefficient in equation (5) by the negative
of the two masks. The physical lag scale is applied later. -/
def c (v : ℝ) := -(D.fraction v:ℂ) * Paths.coefficient α k v

theorem formula (v : ℝ) :
    D.c v = (-1:ℂ)^(k+1) * D.zeta v * theta b δ (W α k v) *
      endpointLead v^(k+1) / leadingGain α v^k := by
  rw [c,fraction,Complex.ofReal_mul,Paths.coefficient,pivot_sign,pow_succ]
  ring

lemma c_off (h : v ∉ D.safe) : D.c v = 0 := by
  simp [c,fraction,D.zeta_off h]

theorem support : tsupport D.c ⊆ D.safe :=
  closure_minimal (fun _ h => Classical.byContradiction fun e => h (D.c_off e)) D.safe_closed

theorem compact : HasCompactSupport D.c :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun _ h => (D.support (subset_closure h)).1)

theorem smooth : ContDiff ℝ ∞ D.c := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : x ∈ D.safe
  · obtain ⟨m,e,_,_⟩ := D.safe_spec h
    have r : ContDiffAt ℝ ∞ D.fraction x :=
      D.zeta_smooth.contDiffAt.mul ((theta_smooth b D.margin).contDiffAt.comp x
        (weight_smooth α k m))
    have f : ContDiffAt ℝ ∞ (fun y => (D.fraction y:ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x r
    exact f.neg.mul (coefficient_smooth m e)
  apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
  exact eventually_of_mem (D.safe_closed.isOpen_compl.mem_nhds h) fun _ hx => D.c_off hx

theorem band : ReturnBand α k D.c D.lo D.hi :=
  ⟨D.pos,D.band_edges.1,D.band_edges.2.2,D.smooth,
    fun _ h => D.c_off (fun m => h m.1),D.active_margin⟩

end Design
end Correction
end Chirp
#print axioms Chirp.Correction.Design.formula
#print axioms Chirp.Correction.Design.support
#print axioms Chirp.Correction.Design.compact
#print axioms Chirp.Correction.Design.smooth
#print axioms Chirp.Correction.Design.band
