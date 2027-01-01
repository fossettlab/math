import Band
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
open MeasureTheory AddCircle Set Module
open scoped InnerProductSpace ContDiff
noncomputable section
namespace Chirp
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

open Filter Topology

theorem periodic_cut {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : f =ᶠ[𝓝 0] 0) (h1 : f =ᶠ[𝓝 1] 0) :
    ∃ d : C(UnitCircle,ℂ), ∃ u : ℝ → ℝ, (∀ x : ℝ, d x = (u x : ℂ)) ∧
      ContDiff ℝ ∞ u ∧ ∀ x ∈ Icc (0:ℝ) 1, u =ᶠ[𝓝 x] f := by
  let g := liftIco (1:ℝ) 0 f
  let u := fun x : ℝ => g x
  have hc : Continuous g := liftIco_zero_continuous
    (h0.eq_of_nhds.trans h1.eq_of_nhds.symm) hf.continuous.continuousOn
  have onI (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) : u x = f x :=
    liftIco_zero_coe_apply hx
  have at0 : u =ᶠ[𝓝 0] 0 := by
    have h : Tendsto (fun t : ℝ => t+1) (𝓝 0) (𝓝 1) := by
      simpa using ((continuousAt_id (x := (0:ℝ))).add_const 1).tendsto
    filter_upwards [h0,h.eventually h1, Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num)
      (show (0:ℝ) < 1 by norm_num)] with t ht ht' ht''
    rcases le_or_gt 0 t with ht0 | ht0
    · exact (onI t ⟨ht0,ht''.2⟩).trans ht
    · have e : u t = u (t+1) := by simp [u]
      exact e.trans ((onI _ ⟨by linarith [ht''.1],by linarith⟩).trans ht')
  have agree (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : u =ᶠ[𝓝 x] f := by
    rcases hx.1.eq_or_lt with e|h
    · subst x; exact at0.trans h0.symm
    rcases hx.2.eq_or_lt with e|k
    · subst x
      have ht : Tendsto (fun t : ℝ => t-1) (𝓝 1) (𝓝 0) := by
        simpa using (continuousAt_id (x := (1:ℝ))).sub_const 1
      filter_upwards [ht.eventually at0,h1] with t i j
      have e : u (t-1) = u t := by simp [u,coe_period]
      exact e.symm.trans (i.trans j.symm)
    filter_upwards [Ioo_mem_nhds h k] with t ht
    exact onI t ⟨ht.1.le,ht.2⟩
  refine ⟨⟨fun z => (g z : ℂ),Complex.continuous_ofReal.comp hc⟩,u,fun _ => rfl,
    contDiff_iff_contDiffAt.mpr ?_,agree⟩
  intro x
  let y := (equivIco 1 0 (x : UnitCircle)).val
  have hy : y ∈ Ico (0:ℝ) 1 := by simpa only [zero_add] using (equivIco 1 0 (x : UnitCircle)).property
  have hs : ContDiffAt ℝ ∞ u y :=
    hf.contDiffAt.congr_of_eventuallyEq (agree y ⟨hy.1,hy.2.le⟩)
  have eq : u = u ∘ (fun t => t-x+y) := by
    funext t
    simp [u,y]
  have ht : ContDiffAt ℝ ∞ u (x-x+y) := by simpa
  exact eq.symm ▸ (ht.comp x (show ContDiffAt ℝ ∞ (fun t => t-x+y) x by fun_prop))

theorem band_cutoff {a b s t : ℝ} (ha : 0 < a) (has : a < s) (hst : s ≤ t)
    (htb : t < b) (hb : b < 1) :
    ∃ d : C(UnitCircle,ℂ), ∃ u : ℝ → ℝ, (∀ x : ℝ, d x = (u x : ℂ)) ∧
      ContDiff ℝ ∞ u ∧ (∀ x ∈ Icc (0:ℝ) 1, x ∉ Ioo a b → u =ᶠ[𝓝 x] 0) ∧
      ∀ x ∈ Icc s t, d (x : UnitCircle) = 1 := by
  let c := (s+t)/2
  let δ := min (s-a) (b-t) / 3
  have hd : 0 < δ := by unfold δ; positivity
  have hl : 3*δ ≤ s-a := by unfold δ; linarith [min_le_left (s-a) (b-t)]
  have hr : 3*δ ≤ b-t := by unfold δ; linarith [min_le_right (s-a) (b-t)]
  let f : ContDiffBump c := ⟨(t-s)/2+δ,(t-s)/2+2*δ,by linarith,by linarith⟩
  have away (x : ℝ) (hx : x ∉ Ioo a b) : ⇑f =ᶠ[𝓝 x] 0 := by
    have h : f.rOut < dist x c := by
      rw [Real.dist_eq,lt_abs]
      change (t-s)/2+2*δ < x-(s+t)/2 ∨ (t-s)/2+2*δ < -(x-(s+t)/2)
      simp only [mem_Ioo,not_and_or,not_lt] at hx
      rcases hx with h|h
      · right; linarith
      · left; linarith
    filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds h)] with y hy
    exact f.zero_of_le_dist (le_of_lt hy)
  obtain ⟨d,u,e,h,g⟩ := periodic_cut f.contDiff
    (away 0 (fun h => (not_lt.mpr ha.le) h.1)) (away 1 (fun h => (not_lt.mpr hb.le) h.2))
  refine ⟨d,u,e,h,fun x hx ho => (g x hx).trans (away x ho),?_⟩
  intro x hx
  have i : x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  rw [e,(g x i).eq_of_nhds,f.one_of_mem_closedBall,Complex.ofReal_one]
  rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
  change -((t-s)/2+δ) ≤ x-(s+t)/2 ∧ x-(s+t)/2 ≤ (t-s)/2+δ
  constructor <;> linarith [hx.1,hx.2]


theorem retained_node {s t : ℝ} {d : C(UnitCircle,ℂ)}
    (one : ∀ x ∈ Icc s t, d (x : UnitCircle) = 1)
    {N : ℕ} (j : ZMod N) (hj : (j.val:ℝ)/N ∈ Icc (1-t) (1-s)) :
    d (freq j) = 1 := by
  have h := one (1-(j.val:ℝ)/N) ⟨by linarith [hj.2],by linarith [hj.1]⟩
  unfold freq
  rw [show 1-(j.val:ℝ)/N = -(j.val:ℝ)/N+1 by ring,coe_add_period] at h
  exact h

lemma label_guard {Φ : UnitCircle → ℝ} (D : SweepBand Φ) {l : ℤ} {S : ℝ}
    (hl : |(l:ℝ)| ≤ S) (var : ∀ x ∈ uIcc D.a D.b, S*|D.q x-D.q₀| < D.h/4) :
    D.guarded l := by
  intro x hx
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans (var x hx).le

end Chirp
#print axioms Chirp.retained_node
#print axioms Chirp.label_guard
#print axioms Chirp.band_cutoff
