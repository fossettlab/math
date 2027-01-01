import Boundary
open scoped ContDiff
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Expansion

@[local fun_prop] lemma ofReal_smooth {n : WithTop ℕ∞} {x : ℝ} :
    ContDiffAt ℝ n Complex.ofReal x := Complex.ofRealCLM.contDiff.contDiffAt

def tone (v : ℝ) := oscillation (-2*Real.pi*v)
def refTerm (a : ℂ) (r v : ℝ) := a / (1 - r*tone v)

theorem reference_sum (a : ℂ) (v : ℝ) {H : ℝ} (hh : 0 < H) :
    HasSum (fun n : ℕ => a * (Real.exp (-1/H) * tone v)^n)
      (refTerm a (Real.exp (-1/H)) v) := by
  have h : ‖(Real.exp (-1/H):ℂ) * tone v‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      tone,osc_norm,mul_one,Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by norm_num) hh
  simpa [refTerm,div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one h).mul_left a

def partialV (F : ℝ × ℝ → ℂ) (k : ℕ) (x : ℝ × ℝ) :=
  iteratedDeriv k (fun t => F (x.1,t)) x.2

theorem smooth_partial {F : ℝ × ℝ → ℂ} {U : Set (ℝ × ℝ)} (hu : IsOpen U)
    (hs : ∀ x ∈ U, ContDiffAt ℝ ∞ F x) (k : ℕ) :
    ∀ x ∈ U, ContDiffAt ℝ ∞ (partialV F k) x := by
  induction k with
  | zero => rw [show partialV F 0 = F by ext x; simp [partialV]]; exact hs
  | succ k ih =>
    intro x hx
    have h := ((ih x hx).fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := ((0,1) : ℝ × ℝ)))
    apply h.congr_of_eventuallyEq
    filter_upwards [hu.mem_nhds hx] with y hy
    have d := ((ih y hy).differentiableAt (by simp)).hasFDerivAt
    have e := d.comp_hasDerivAt y.2 ((hasDerivAt_const y.2 y.1).prodMk (hasDerivAt_id' y.2))
    unfold partialV
    rw [iteratedDeriv_succ]
    exact e.deriv

def quotient (a : ℂ) (x : ℝ × ℝ) :=
  a * tone x.2 / ((1-x.1*tone x.2)*(1-tone x.2))

theorem reference_rate (a : ℂ) {K : Set ℝ} (hk : IsCompact K)
    (gap : ∀ v ∈ K, tone v ≠ 1) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 0 < H → ∀ v ∈ K,
      ‖iteratedDeriv k (fun w => refTerm a (Real.exp (-1/H)) w - refTerm a 1 w) v‖ ≤ C/H := by
  let g := fun x : ℝ × ℝ => (1-x.1*tone x.2)*(1-tone x.2)
  let U := {x | g x ≠ 0}
  have op : IsOpen U := isOpen_ne_fun (by unfold g tone oscillation; fun_prop) continuous_const
  have hs : ∀ x ∈ U, ContDiffAt ℝ ∞ (quotient a) x := by
    intro x hx
    unfold quotient
    simp only [div_eq_mul_inv]
    have h : ContDiffAt ℝ ∞ g x := by unfold g tone oscillation; fun_prop
    exact (show ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => a * tone y.2) x by
      unfold tone oscillation; fun_prop).mul (h.inv hx)
  have sub : Icc (0:ℝ) 1 ×ˢ K ⊆ U := by
    rintro ⟨r,v⟩ ⟨hr,hv⟩
    change (1-r*tone v)*(1-tone v) ≠ 0
    have hn := gap v hv
    refine mul_ne_zero (sub_ne_zero.mpr ?_) (sub_ne_zero.mpr (Ne.symm hn))
    intro e
    have z := congrArg norm e
    simp [tone,osc_norm,abs_of_nonneg hr.1] at z
    exact hn (by simpa [← z] using e.symm)
  obtain ⟨C,b⟩ := (isCompact_Icc.prod hk).exists_bound_of_continuousOn
    (f := partialV (quotient a) k)
    (fun x hx => (smooth_partial op hs k x (sub hx)).continuousAt.continuousWithinAt)
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro H hh v hv
  let r := Real.exp (-1/H)
  have hr : r ∈ Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hh.le)⟩
  have h := sub (show (r,v) ∈ Icc (0:ℝ) 1 ×ˢ K from ⟨hr,hv⟩)
  have he : (fun w => refTerm a r w - refTerm a 1 w) =ᶠ[𝓝 v]
      fun w => ((r:ℂ)-1) * quotient a (r,w) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually
      (op.eventually_mem h)] with w hw
    change (1-r*tone w)*(1-tone w) ≠ 0 at hw
    obtain ⟨m,n⟩ := mul_ne_zero_iff.mp hw
    simp only [refTerm,quotient,Complex.ofReal_one,one_mul]
    field_simp
    ring
  have hc : ContDiffAt ℝ ∞ (fun w => quotient a (r,w)) v :=
    (hs _ h).comp v (contDiffAt_const.prodMk contDiffAt_id)
  rw [he.iteratedDeriv_eq k,iteratedDeriv_const_mul (n := k) _ (hc.of_le (show (k : WithTop ℕ∞) ≤ ∞ by exact_mod_cast (le_top : (k:ℕ∞) ≤ ⊤))),norm_mul]
  have small : ‖(r:ℂ)-1‖ ≤ 1/H := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hr.2)]
    unfold r
    rw [neg_div]
    linarith [Real.add_one_le_exp (-(1/H))]
  rw [show max C 0/H = 1/H*max C 0 by ring]
  exact mul_le_mul small ((b (r,v) ⟨hr,hv⟩).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)

end Expansion
end Chirp
#print axioms Chirp.Expansion.reference_sum
#print axioms Chirp.Expansion.smooth_partial
#print axioms Chirp.Expansion.reference_rate
