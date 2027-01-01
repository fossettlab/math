import Reference
import Paired
open scoped ContDiff
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Expansion

open Term
attribute [local fun_prop] ofReal_smooth
variable {U K : Set ℝ} {δ : ℝ} {p q : ℝ → ℝ}

lemma retained_smooth (hp : ContDiff ℝ ∞ p) (a : Term) (hd : 0 < δ) (hu : IsOpen U)
    (gap : ∀ v ∈ U, ∀ z : ℤ, δ*weight z ≤ |p 0-(v+z)|)
    (H : ℝ) (N k : ℕ) {v : ℝ} (hv : v ∈ U) :
    ContDiffAt ℝ k (retained hp a H N) v := by
  have c (t : ℕ) : ContDiffAt ℝ k (total p (boundary hp a (t+1))) v := by
    apply ContDiffOn.contDiffAt _ (hu.mem_nhds hv)
    apply contDiffOn_of_differentiableOn_deriv (n := (k:ℕ∞))
    intro m _ w hw
    obtain ⟨_,_,e⟩ := boundary_series hp a hd hu gap (Nat.succ_pos t) m
    exact (e w hw).2.2.2.differentiableAt.differentiableWithinAt.congr
      (iteratedDerivWithin_of_isOpen hu) (iteratedDerivWithin_of_isOpen hu hw)
  unfold retained
  simp only [div_eq_mul_inv]
  fun_prop

def endpointSymbol (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (a b : Term) (c : ℂ) (H : ℝ) (N : ℕ) (v : ℝ) :=
  refTerm c (Real.exp (-1/H)) v / Real.sqrt H +
    retained hq b H N v - retained hp a H N v

theorem endpoint_rate (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (a b : Term) (c : ℂ) (hd : 0 < δ) (hu : IsOpen U)
    (gp : ∀ v ∈ U, ∀ z : ℤ, δ*weight z ≤ |p 0-(v+z)|)
    (gq : ∀ v ∈ U, ∀ z : ℤ, δ*weight z ≤ |q 0-(v+z)|)
    (hk : IsCompact K) (sub : K ⊆ U) (gap : ∀ v ∈ K, tone v ≠ 1) (N k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 1 ≤ H → ∀ v ∈ K,
      ‖iteratedDeriv k (fun w => endpointSymbol hp hq a b c H N w -
        refTerm c 1 w / Real.sqrt H) v‖ ≤ C*Real.sqrt H/H^2 := by
  obtain ⟨A,ha,ba⟩ := retained_rate hp a hd hu gp N k
  obtain ⟨B,hb,bb⟩ := retained_rate hq b hd hu gq N k
  obtain ⟨D,hd',bd⟩ := reference_rate c hk gap k
  refine ⟨D+B+A,by positivity,?_⟩
  intro H hh v hv
  have pos : 0 < H := by linarith
  have sq := Real.sqrt_pos.mpr pos
  let r := Real.exp (-1/H)
  let F := fun w => refTerm c r w - refTerm c 1 w
  have ref (t : ℝ) (hn : 1 - t*tone v ≠ 0) : ContDiffAt ℝ k (refTerm c t) v := by
    unfold refTerm
    simp only [div_eq_mul_inv]
    have hc : ContDiffAt ℝ k (fun w => 1 - t*tone w) v := by unfold tone oscillation; fun_prop
    exact contDiffAt_const.mul (hc.inv hn)
  have hn : 1 - r*tone v ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    have z := congrArg norm e
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      tone,osc_norm,mul_one] at z
    exact (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ)<0) pos)).ne z.symm
  have hc : ContDiffAt ℝ k F v := (ref r hn).sub (ref 1 (by simpa using
    (sub_ne_zero.mpr (Ne.symm (gap v hv)))))
  let G := fun w => F w / (Real.sqrt H:ℂ)
  have hg : ContDiffAt ℝ k G v := by simp only [G,div_eq_mul_inv]; exact hc.mul contDiffAt_const
  have i := retained_smooth hp a hd hu gp H N k (sub hv)
  have j := retained_smooth hq b hd hu gq H N k (sub hv)
  have e : (fun w => endpointSymbol hp hq a b c H N w - refTerm c 1 w / Real.sqrt H) =
      G + retained hq b H N - retained hp a H N := by
    funext w
    simp only [G,F,r,endpointSymbol,Pi.sub_apply,Pi.add_apply,sub_div]
    ring
  have hj : ContDiffAt ℝ k (G + retained hq b H N) v := hg.add j
  rw [e,iteratedDeriv_sub hj i,iteratedDeriv_add hg j]
  have m : ‖iteratedDeriv k G v‖ ≤ D*Real.sqrt H/H^2 := by
    unfold G
    rw [iteratedDeriv_div_const,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos sq]
    apply (div_le_div_of_nonneg_right (bd H pos v hv) sq.le).trans
    exact le_of_eq (by field_simp; nlinarith [Real.sq_sqrt pos.le])
  apply (norm_sub_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add m (bb H hh v (sub hv))))
    (ba H hh v (sub hv))).trans
  exact le_of_eq (by ring)

end Expansion
end Chirp
#print axioms Chirp.Expansion.retained_smooth
#print axioms Chirp.Expansion.endpoint_rate
