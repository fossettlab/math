import GuardedFactors

open MeasureTheory AddCircle Set Module Filter Topology
open scoped ContDiff
noncomputable section
namespace Chirp
namespace Expansion
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

/-- A bounded measurable circle multiplier, acting on the existing lattice. -/
structure Multiplier where
  m : UnitCircle → ℂ
  measurable : Measurable m
  bounded : ∃ C : ℝ, ∀ z, ‖m z‖ ≤ C

namespace Multiplier

def circle (d : C(UnitCircle,ℂ)) : Multiplier :=
  ⟨d,d.continuous.measurable,by
    obtain ⟨C,b⟩ := isCompact_univ.exists_bound_of_continuousOn d.continuous.continuousOn
    exact ⟨C,fun z => b z (mem_univ _)⟩⟩

def reflect {F : ℝ → ℂ} (hf : Continuous F) : Multiplier :=
  ⟨fun z => F (physical z),hf.measurable.comp physical_measurable,by
    obtain ⟨C,b⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuousOn (s := Icc (0:ℝ) 1))
    refine ⟨C,fun z => b _ ?_⟩
    have h : physical z ∈ Ico (0:ℝ) 1 := by
      simpa only [zero_add,physical] using (equivIco 1 0 (-z)).property
    exact ⟨h.1,h.2.le⟩⟩

variable (M : Multiplier)

lemma mem (y : Lattice) :
    MemLp (fun z => M.m z * inverseSeries y z) 2 haarAddCircle := by
  obtain ⟨C,b⟩ := M.bounded
  apply (Lp.memLp (inverseSeries y)).of_le_mul (c := C)
    (M.measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
  filter_upwards with z
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (b z) (norm_nonneg _)

def action : Lattice →ₗ[ℂ] Lattice where
  toFun y := fourierBasis.repr ((M.mem y).toLp _)
  map_add' y w := by
    rw [← map_add]
    congr 1
    apply Lp.ext
    filter_upwards [(M.mem (y+w)).coeFn_toLp,(M.mem y).coeFn_toLp,(M.mem w).coeFn_toLp,
      Lp.coeFn_add ((M.mem y).toLp _) ((M.mem w).toLp _),
      Lp.coeFn_add (inverseSeries y) (inverseSeries w)] with z u v t h g
    rw [u,h,Pi.add_apply,v,t,← mul_add,← Pi.add_apply,← g]
    simp [inverseSeries]
  map_smul' c y := by
    simp only [RingHom.id_apply,← map_smul]
    congr 1
    apply Lp.ext
    filter_upwards [(M.mem (c • y)).coeFn_toLp,(M.mem y).coeFn_toLp,
      Lp.coeFn_smul c ((M.mem y).toLp _),Lp.coeFn_smul c (inverseSeries y)] with z u v h g
    rw [u,h,Pi.smul_apply,v,← mul_smul_comm,← Pi.smul_apply,← g]
    simp [inverseSeries]

theorem symbol (y : Lattice) :
    inverseSeries (M.action y) =ᵐ[haarAddCircle] fun z => M.m z * inverseSeries y z := by
  change fourierBasis.repr.symm (fourierBasis.repr ((M.mem y).toLp _)) =ᵐ[_] _
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact (M.mem y).coeFn_toLp

lemma estimate {x y : Lattice} {C : ℝ}
    (h : ∀ᵐ z ∂haarAddCircle, ‖inverseSeries x z‖ ≤ C * ‖inverseSeries y z‖) :
    ‖x‖ ≤ C * ‖y‖ := by
  simpa only [inverseSeries,LinearIsometryEquiv.norm_map] using
    Lp.norm_le_mul_norm_of_ae_le_mul h

theorem gain {C : ℝ} (h : ∀ z, ‖M.m z‖ ≤ C) (y : Lattice) :
    ‖M.action y‖ ≤ C * ‖y‖ := by
  apply estimate
  filter_upwards [M.symbol y] with z e
  rw [e,norm_mul]
  exact mul_le_mul_of_nonneg_right (h z) (norm_nonneg _)

/-- The sign matches the finite cut at auxiliary lag n-s, for arbitrary F. -/
theorem entry {F : ℝ → ℂ} (hf : Continuous F) (s n : ℤ) :
    (reflect hf).action (impulse s) n = lagCoeff F (n-s) := by
  have e : inverseSeries (impulse s) =ᵐ[haarAddCircle] ⇑(fourier s) := by
    unfold inverseSeries impulse
    rw [HilbertBasis.repr_symm_single,coe_fourierBasis]
    exact coeFn_fourierLp 2 s
  rw [← reflected_coeff]
  let y := (reflect hf).action (impulse s)
  have r : y n = fourierCoeff (inverseSeries y) n := by
    rw [← fourierBasis_repr,inverseSeries,LinearIsometryEquiv.apply_symm_apply]
  rw [r]
  unfold fourierCoeff
  apply integral_congr_ae
  filter_upwards [(reflect hf).symbol (impulse s),e] with z a b
  change inverseSeries y z = _ at a
  rw [a,b]
  simp only [smul_eq_mul,reflect,show -(n-s) = -n+s by ring,fourier_add]
  ring

end Multiplier

namespace Guards
variable {α a b : ℝ} {k H : ℕ} {c : ℝ → ℂ} (G : Guards α)

theorem sharp_continuous (hh : 0 < H) : Continuous (G.sharp H) := by
  obtain ⟨M,hm⟩ := exists_nat_gt (extraRadius α G.r*H)
  rw [sharp,funext (chirp_finite G.active.pos G.hr hh hm)]
  unfold tone oscillation
  fun_prop

def corrected (k : ℕ) (c : ℝ → ℂ) :=
  correctedSymbol (taper G.active.pos G.hr) α k c

theorem corrected_continuous (R : ReturnBand α k c a b) (hh : 0 < H) :
    Continuous (G.corrected k c H) := by
  have h : Continuous (returnSymbol α k c H) := by
    rw [funext (R.phase H)]
    have := R.smooth.continuous
    unfold quadratic oscillation
    fun_prop
  exact (G.sharp_continuous hh).add (continuous_const.mul h)

def sharpOp (hh : 0 < H) := (Multiplier.reflect (G.sharp_continuous hh)).action

def correctedOp (R : ReturnBand α k c a b) (hh : 0 < H) :=
  (Multiplier.reflect (G.corrected_continuous R hh)).action

theorem sharp_entry (hh : 0 < H) (s n : ℤ) :
    G.sharpOp hh (impulse s) n = chirpCoefficient (taper G.active.pos G.hr) α H (n-s) := by
  rw [sharpOp,Multiplier.entry,sharp,chirp_lagCoeff G.active.pos G.hr hh]

theorem corrected_entry (R : ReturnBand α k c a b) (hh : 0 < H) (s n : ℤ) :
    G.correctedOp R hh (impulse s) n = chirpCoefficient (taper G.active.pos G.hr) α H (n-s) +
      returnScale H k * lagCoeff (returnSymbol α k c H) (n-s) := by
  rw [correctedOp,Multiplier.entry,corrected,R.coeff_add G.hr hh,chirp_lagCoeff G.active.pos G.hr hh]

end Guards
end Expansion
end Chirp

#print axioms Chirp.Expansion.Multiplier.symbol
#print axioms Chirp.Expansion.Multiplier.gain
#print axioms Chirp.Expansion.Multiplier.entry
#print axioms Chirp.Expansion.Guards.sharp_entry
#print axioms Chirp.Expansion.Guards.corrected_entry
