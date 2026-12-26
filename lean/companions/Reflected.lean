import Slow
import Cutoff
import CutSymbol

open MeasureTheory AddCircle Set Module Filter Topology
open scoped ContDiff
noncomputable section
namespace Chirp
namespace Expansion
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

/-- The physical frequency v in [0,1) of a point in the positive synthesis basis.
Use -x on the circle so the zero node is represented by 0. -/
def physical (z : UnitCircle) : ℝ := (equivIco 1 0 (-z)).val

theorem physical_measurable : Measurable physical :=
  measurable_subtype_coe.comp ((measurableEquivIco 1 0).measurable.comp measurable_neg)

lemma physical_neg {v : ℝ} (hv : v ∈ Ico (0:ℝ) 1) :
    physical (- (v : UnitCircle)) = v := by
  rw [physical,neg_neg]
  exact equivIco_coe_of_mem (by simpa using hv)

theorem physical_interior {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    physical x = 1-x := by
  have h : ((1-x : ℝ) : UnitCircle) = -(x : UnitCircle) := by
    rw [show 1-x = -x+1 by ring,coe_add_period,coe_neg]
  rw [physical,← h]
  apply equivIco_coe_of_mem
  simp only [mem_Ico,zero_add]
  constructor <;> linarith [hx.1,hx.2]

theorem physical_freq {N : ℕ} [NeZero N] (j : ZMod N) :
    physical (freq j) = (j.val:ℝ)/N := by
  rw [freq,neg_div,coe_neg]
  apply physical_neg
  have h : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  exact ⟨by positivity,(div_lt_one h).mpr (by exact_mod_cast j.val_lt)⟩

/-- No extra reversal of the auxiliary lag. This also fixes the return sign. -/
theorem reflected_coeff (F : ℝ → ℂ) (l : ℤ) :
    fourierCoeff (fun z => F (physical z)) l = lagCoeff F l := by
  rw [fourierCoeff_eq_intervalIntegral _ _ (-1),neg_add_cancel,one_div,inv_one,one_smul]
  have e := intervalIntegral.integral_comp_neg (a := 0) (b := 1)
    (fun x : ℝ => @fourier 1 (-l) x • F (physical x))
  rw [neg_zero] at e
  rw [← e,intervalIntegral.integral_of_le zero_le_one,lagCoeff,
    ← integral_Ico_eq_integral_Ioc,← integral_Ico_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ico
  intro v hv
  dsimp only
  rw [fourier_coe_apply,coe_neg,physical_neg hv,smul_eq_mul,mul_comm,oscillation]
  congr 2
  push_cast
  ring

/-- The phase is measurable across the seam and the branch boundary.
Only its restrictions to the guarded bands need to be smooth. -/
def reflectedPhase (α : ℝ) (z : UnitCircle) : ℝ :=
  if physical z < α then -(physical z)^2/(2*α) else -physical z

theorem phase_measurable (α : ℝ) : Measurable (reflectedPhase α) := by
  exact Measurable.ite (measurableSet_lt physical_measurable measurable_const)
    (((physical_measurable.pow_const 2).neg).div_const _) physical_measurable.neg

theorem rotor_sweep (α H : ℝ) (l : ℤ) (z : UnitCircle) :
    rotor (reflectedPhase α) H l z = sweepUnit α H (physical z) ^ l := by
  unfold rotor reflectedPhase sweepUnit SaddleBand.carrier oscillation
  split <;> rw [← Complex.exp_int_mul] <;> congr 1 <;> push_cast <;> ring

theorem rotor_shift (α H : ℝ) (l d : ℤ) (z : UnitCircle) :
    rotor (reflectedPhase α) H (l+d) z =
      sweepUnit α H (physical z) ^ d * rotor (reflectedPhase α) H l z := by
  have h : sweepUnit α H (physical z) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [sweepUnit_norm]; exact one_ne_zero)
  rw [rotor_sweep,rotor_sweep,add_comm,zpow_add₀ h]

def speedAt (α v : ℝ) := if v < α then v/α else 1

/-- An A.3 band with a specified physical enlargement and center speed.
The inner closed interval can contain either endpoint of the retained nodes. -/
theorem make_sweep {α a b s t h : ℝ} (ha : 0 < α)
    (lo : 0 < a) (ls : a < s) (st : s ≤ t) (tb : t < b) (hi : b < 1)
    (branch : b < α ∨ α < a) (hh : 0 < h) :
    ∃ D : SweepBand (reflectedPhase α),
      D.a = 1-b ∧ D.b = 1-a ∧ D.h = h ∧ D.q₀ = speedAt α ((s+t)/2) ∧
      (∀ x, D.q x = speedAt α (1-x)) ∧
      ∀ {N : ℕ} (j : ZMod N), (j.val:ℝ)/N ∈ Icc s t → D.d (freq j) = 1 := by
  have l : 0 < 1-b := by linarith
  have r : 1-a < 1 := by linarith
  have ab : 1-b < 1-a := by linarith
  obtain ⟨d,u,cut,sm,away,one⟩ := band_cutoff (s := 1-t) (t := 1-s)
    l (by linarith) (by linarith) (by linarith) r
  let q := fun x => speedAt α (1-x)
  let phase := fun x : ℝ => if 1-x < α then -(1-x)^2/(2*α) else -(1-x)
  have inside (x : ℝ) (hx : x ∈ uIcc (1-b) (1-a)) : 1-x ∈ Icc a b := by
    rw [uIcc_of_le ab.le] at hx
    constructor <;> linarith [hx.1,hx.2]
  have act (x : ℝ) (hx : 1-x < α) : ∀ᶠ t in 𝓝 x, 1-t < α :=
    (show Continuous (fun t : ℝ => 1-t) by fun_prop).continuousAt.eventually (gt_mem_nhds hx)
  have off (x : ℝ) (hx : α < 1-x) : ∀ᶠ t in 𝓝 x, α < 1-t :=
    (show Continuous (fun t : ℝ => 1-t) by fun_prop).continuousAt.eventually (lt_mem_nhds hx)
  refine ⟨⟨1-b,1-a,l,ab,r,q,phase,?_,?_,?_,d,u,cut,sm,away,h,hh,speedAt α ((s+t)/2)⟩,
    rfl,rfl,rfl,rfl,fun _ => rfl,?_⟩
  · intro x hx
    rw [uIcc_of_le ab.le] at hx
    rw [reflectedPhase,physical_interior (x := x) ⟨l.trans_le hx.1,hx.2.trans_lt r⟩]
  · intro x hx
    rcases branch with e|e
    · apply (show ContDiff ℝ ∞ (fun t : ℝ => (1-t)/α) by fun_prop).contDiffAt.congr_of_eventuallyEq
      filter_upwards [act x ((inside x hx).2.trans_lt e)] with t ht
      exact if_pos ht
    · apply (show ContDiff ℝ ∞ (fun _ : ℝ => (1:ℝ)) by fun_prop).contDiffAt.congr_of_eventuallyEq
      filter_upwards [off x (e.trans_le (inside x hx).1)] with t ht
      exact if_neg ht.not_gt
  · rcases branch with e|e
    · left
      refine ⟨quadratic α,?_⟩
      intro x hx
      have hv := (inside x hx).2.trans_lt e
      constructor
      · have hd := (((hasDerivAt_id' (q x)).pow 2).const_mul α).div_const 2
        unfold quadratic
        convert hd using 1 <;> first | rfl | (simp [q,speedAt,hv]; field_simp)
      · filter_upwards [act x hv] with t ht
        simp only [phase,q,speedAt,if_pos ht,quadratic]
        field_simp
        ring
    · right
      intro x hx
      have hv := e.trans_le (inside x hx).1
      refine ⟨if_neg hv.not_gt,?_⟩
      filter_upwards [off x hv] with t ht
      simp only [phase,if_neg ht.not_gt]
      ring
  · intro N j hj
    apply retained_node one
    simp only [sub_sub_cancel]
    exact hj

end Expansion
end Chirp

#print axioms Chirp.Expansion.physical_measurable
#print axioms Chirp.Expansion.physical_interior
#print axioms Chirp.Expansion.physical_freq
#print axioms Chirp.Expansion.reflected_coeff
#print axioms Chirp.Expansion.phase_measurable
#print axioms Chirp.Expansion.rotor_sweep
#print axioms Chirp.Expansion.rotor_shift
#print axioms Chirp.Expansion.make_sweep
