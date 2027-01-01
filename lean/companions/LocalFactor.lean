import Reflected

open MeasureTheory AddCircle Set Module Filter Topology
open scoped ContDiff
noncomputable section
namespace Chirp
namespace Expansion
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

variable {Φ : UnitCircle → ℝ} (D : SweepBand Φ)

/-- The argument is a physical frequency. No regularity is required outside
the open enlargement, even at its endpoints. -/
def insideBand (v : ℝ) : Prop := 1-v ∈ Ioo D.a D.b

def covers (U : Set ℝ) := ∀ v, insideBand D v → v ∈ U

def gated (F : ℝ → ℂ) (z : UnitCircle) := D.d z * F (physical z)

lemma cut_smooth : ContDiff ℝ ∞ (fun t : ℝ => D.d t) := by
  simp_rw [D.realCut]
  exact Complex.ofRealCLM.contDiff.comp D.cutoff

lemma cut_off {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (ho : x ∉ Ioo D.a D.b) :
    (fun t : ℝ => D.d t) =ᶠ[𝓝 x] 0 := by
  filter_upwards [D.away x hx ho] with y hy
  simp [D.realCut,hy]

lemma gated_off (F : ℝ → ℂ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (ho : x ∉ Ioo D.a D.b) :
    (fun t : ℝ => gated D F t) =ᶠ[𝓝 x] 0 := by
  filter_upwards [cut_off D hx ho] with y hy
  change D.d y = 0 at hy
  simp [gated,hy]

lemma gated_on (F : ℝ → ℂ) {x : ℝ} (hx : x ∈ Ioo D.a D.b) :
    (fun t : ℝ => gated D F t) =ᶠ[𝓝 x] fun t : ℝ => D.d t * F (1-t) := by
  filter_upwards [Ioo_mem_nhds (D.ha.trans hx.1) (hx.2.trans D.hb)] with y hy
  exact congrArg (fun v => D.d y * F v) (physical_interior hy)

lemma finite_order (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by
  exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤)

/-- Reflection gives the exact sign at every derivative order. -/
theorem gated_deriv (F : ℝ → ℂ) {x : ℝ} (hx : x ∈ Ioo D.a D.b)
    (hf : ContDiffAt ℝ ∞ F (1-x)) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => gated D F t) x =
    ∑ i ∈ Finset.range (n+1), (n.choose i:ℂ) * iteratedDeriv i (fun t : ℝ => D.d t) x *
      ((-1:ℝ)^(n-i) • iteratedDeriv (n-i) F (1-x)) := by
  have h : ContDiffAt ℝ ∞ (fun t => F (1-t)) x :=
    hf.comp x (show ContDiffAt ℝ ∞ (fun t : ℝ => 1-t) x by fun_prop)
  rw [(gated_on D F hx).iteratedDeriv_eq n,iteratedDeriv_fun_mul (n := n)
    ((cut_smooth D).contDiffAt.of_le (finite_order n)) (h.of_le (finite_order n))]
  simp_rw [iteratedDeriv_comp_const_sub]

theorem gated_smooth {F : ℝ → ℂ} (hf : ∀ v, insideBand D v → ContDiffAt ℝ ∞ F v) :
    ContDiff ℝ ∞ (fun t : ℝ => gated D F t) := by
  let g := fun t : ℝ => gated D F t
  have onI (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ ∞ g x := by
    by_cases hi : x ∈ Ioo D.a D.b
    · have h := hf (1-x) (by simpa [insideBand] using hi)
      have e := h.comp x (show ContDiffAt ℝ ∞ (fun t : ℝ => 1-t) x by fun_prop)
      exact ((cut_smooth D).contDiffAt.mul e).congr_of_eventuallyEq (gated_on D F hi)
    exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq (gated_off D F hx hi)
  apply contDiff_iff_contDiffAt.mpr
  intro x
  let y := (equivIco 1 0 (x : UnitCircle)).val
  have hy : y ∈ Ico (0:ℝ) 1 := by simpa only [zero_add] using (equivIco 1 0 (x : UnitCircle)).property
  have he : g = g ∘ (fun t => t-x+y) := by
    funext t
    simp [g,y]
  have hs : ContDiffAt ℝ ∞ g (x-x+y) := by simpa using onI y ⟨hy.1,hy.2.le⟩
  change ContDiffAt ℝ ∞ g x
  exact he.symm ▸ hs.comp x (show ContDiffAt ℝ ∞ (fun t => t-x+y) x by fun_prop)

/-- A family on a single physical band with a common rate in the horizon.
Each derivative order can have its own constant. -/
structure SlowOn (F : ℝ → ℝ → ℂ) (ρ : ℝ → ℝ) : Prop where
  nonneg : ∀ H, 1 ≤ H → 0 ≤ ρ H
  smooth : ∀ H, 1 ≤ H → ∀ v, insideBand D v → ContDiffAt ℝ ∞ (F H) v
  bound : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ H, 1 ≤ H → ∀ v, insideBand D v →
    ‖iteratedDeriv n (F H) v‖ ≤ C * ρ H

variable {D} {F : ℝ → ℝ → ℂ} {ρ : ℝ → ℝ}

def SlowOn.symbol (h : SlowOn D F ρ) {H : ℝ} (hh : 1 ≤ H) : C(UnitCircle,ℂ) :=
  ⟨gated D (F H), (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1:ℝ))).continuous_iff.mpr
    (gated_smooth D (h.smooth H hh)).continuous⟩

theorem SlowOn.transfer (h : SlowOn D F ρ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H, 1 ≤ H → ∀ x ∈ Icc (0:ℝ) 1,
      ‖iteratedDeriv n (fun t : ℝ => gated D (F H) t) x‖ ≤ C * ρ H := by
  choose B hb bd using h.bound
  have c (i : ℕ) := isCompact_Icc.exists_bound_of_continuousOn
    (((cut_smooth D).continuous_iteratedDeriv i (finite_order i)).continuousOn (s := Icc (0:ℝ) 1))
  choose A a using c
  let w := fun i => (n.choose i:ℝ) * max (A i) 0 * B (n-i)
  have hw : 0 ≤ ∑ i ∈ Finset.range (n+1), w i :=
    Finset.sum_nonneg fun i _ => mul_nonneg
      (mul_nonneg (by positivity) (le_max_right _ _)) (hb _)
  refine ⟨_,hw,?_⟩
  intro H hh x hx
  have hp := h.nonneg H hh
  by_cases hi : x ∈ Ioo D.a D.b
  · have hv : insideBand D (1-x) := by simpa [insideBand] using hi
    rw [gated_deriv D _ hi (h.smooth _ hh _ hv),Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul,norm_mul,norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
      Complex.norm_natCast]
    unfold w
    rw [mul_assoc _ (B _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((a i x hx).trans (le_max_left _ _))
      (by positivity)) (bd _ _ hh _ hv) (norm_nonneg _) (by positivity)
  · rw [(gated_off D (F H) hx hi).iteratedDeriv_eq n]
    simpa using mul_nonneg hw hp

/-- Unlike sampleDiag, the argument of F here is the original carrier j/N. -/
def physicalDiag {N : ℕ} {J : Finset (ZMod N)} (f : ℝ → ℂ) (x : Amplitudes J) :
    Amplitudes J :=
  WithLp.toLp 2 fun j => f ((j.val.val:ℝ)/N) * x j

theorem SlowOn.nodes (h : SlowOn D F ρ) {H : ℝ} (hh : 1 ≤ H)
    {N : ℕ} [NeZero N] {J : Finset (ZMod N)} (hn : ∀ j : J, D.d (freq j.val) = 1)
    (x : Amplitudes J) : sampleDiag (h.symbol hh) x = physicalDiag (F H) x := by
  ext j
  simp [sampleDiag,physicalDiag,SlowOn.symbol,gated,hn j,physical_freq]

/-- The estimate is uniform in the sample length, carrier set, transport label
and row restriction. Retain the horizon scale, including for d_H and the errors. -/
theorem SlowOn.localize (h : SlowOn D F ρ) (hm : Measurable Φ) {p : ℕ} (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 1 ≤ H → ∀ l a : ℤ,
      ∀ {N : ℕ} [NeZero N] (J : Finset (ZMod N)), (∀ j : J, D.d (freq j.val) = 1) →
      ∃ R : Amplitudes J →ₗ[ℂ] (ℤ → ℂ), (finrank ℂ R.range : ℝ) ≤ 4*(Real.sqrt H+1) ∧
        ∀ x, R x = 0 → ∀ y : Lattice,
        (inverseSeries y =ᵐ[haarAddCircle] fun z =>
            gated D (F H) z * inverseSeries (transport hm H l (synth a 0 x)) z) →
        ∀ S : Set ℤ, ‖timeMask S (y -
            transport hm H l (synth a 0 (physicalDiag (F H) x)))‖ ≤ C * ρ H / H^p * ‖x‖ := by
  obtain ⟨C,hc,b⟩ := h.transfer (2*p+1)
  refine ⟨8*2^(2*p+1)*C,by positivity,?_⟩
  intro H hh l a N inst J hn
  have hρ := h.nonneg H hh
  obtain ⟨R,r,e⟩ := slow_factor hm H hh l a (h.symbol hh) hp
    (mul_nonneg hc hρ) (gated_smooth D (h.smooth H hh))
    (gated_off D (F H) (by simp) (fun he => (not_lt.mpr D.ha.le) he.1))
    (gated_off D (F H) (by simp) (fun he => (not_lt.mpr D.hb.le) he.2))
    (fun _ ht => b _ hh _ (by rw [uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le,ht.2⟩)) J
  refine ⟨R,r,?_⟩
  intro x hx y hy S
  rw [← h.nodes hh hn, mul_assoc _ C]
  exact e x hx y hy S

theorem fixed_slow (D : SweepBand Φ) {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) :
    SlowOn D (fun _ => c) (fun _ => 1) := by
  refine ⟨fun _ _ => zero_le_one,fun _ _ _ _ => hc.contDiffAt,?_⟩
  intro n
  obtain ⟨C,b⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hc.continuous_iteratedDeriv n (finite_order n)).continuousOn (s := Icc (0:ℝ) 1))
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro H hh v hv
  rw [mul_one]
  exact (b v ⟨by linarith [hv.2,D.hb],by linarith [hv.1,D.ha]⟩).trans (le_max_left _ _)

end Expansion
end Chirp
#print axioms Chirp.Expansion.gated_deriv
#print axioms Chirp.Expansion.gated_smooth
#print axioms Chirp.Expansion.SlowOn.transfer
#print axioms Chirp.Expansion.SlowOn.nodes
#print axioms Chirp.Expansion.SlowOn.localize
#print axioms Chirp.Expansion.fixed_slow
