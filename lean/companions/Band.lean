import Kernel
open MeasureTheory AddCircle Set Module
open scoped InnerProductSpace ContDiff
noncomputable section
namespace Chirp
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

open Filter Topology

lemma regular_fixed {ι : Type} {a b : ℝ} {flat : Prop} {f : ℝ → ℝ}
    (hs : ∀ x ∈ uIcc a b, ContDiffAt ℝ ∞ f x)
    (hz : flat → f =ᶠ[𝓝 a] 0 ∧ f =ᶠ[𝓝 b] 0) (n : ℕ) :
    Regular a b flat n (fun _ : ι => f) := by
  induction n generalizing f with
  | zero =>
    have hc : ContinuousOn f (uIcc a b) :=
      fun x hx => (hs x hx).continuousAt.continuousWithinAt
    obtain ⟨C,hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hc
    exact ⟨fun _ => hc,⟨max C 0,le_max_right _ _,fun _ x hx =>
      (hC x hx).trans (le_max_left _ _)⟩,fun h _ =>
      ⟨(hz h).1.eq_of_nhds,(hz h).2.eq_of_nhds⟩⟩
  | succ n ih =>
    refine ⟨ih hs hz, fun _ => deriv f, ih (fun x hx =>
      (hs x hx).derivWithin (by simp)) ?_,fun _ x hx =>
      ((hs x hx).differentiableAt (by simp)).hasDerivAt⟩
    intro h
    simpa using And.intro (hz h).1.deriv (hz h).2.deriv

theorem cutoff_jet {f : ℝ → ℂ} (hs : ContDiff ℝ ∞ f)
    (h0 : f =ᶠ[𝓝 0] 0) (h1 : f =ᶠ[𝓝 1] 0) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ Jet r C (fun k => iteratedDeriv k f) := by
  have smooth (k : ℕ) (x : ℝ) : ContDiffAt ℝ ∞ (iteratedDeriv k f) x := by
    induction k with
    | zero => simpa using hs.contDiffAt (x := x)
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.derivWithin (by simp)
  have vanish (x : ℝ) (h : f =ᶠ[𝓝 x] 0) (k : ℕ) : iteratedDeriv k f =ᶠ[𝓝 x] 0 := by
    induction k with
    | zero => simpa
    | succ k ih => rw [iteratedDeriv_succ]; simpa using ih.deriv
  have cont (k : ℕ) : Continuous (iteratedDeriv k f) :=
    continuous_iff_continuousAt.mpr fun x => (smooth k x).continuousAt
  obtain ⟨C,b⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    ((cont r).continuousOn (s := uIcc 0 1))
  refine ⟨max C 0,le_max_right _ _,?_,fun i _ => (cont _).intervalIntegrable _ _,
    fun i _ => (vanish 1 h1 i).eq_of_nhds.trans (vanish 0 h0 i).eq_of_nhds.symm,
    fun x hx => (b x (uIoc_subset_uIcc hx)).trans (le_max_left _ _)⟩
  intro i _ x _
  rw [iteratedDeriv_succ]
  exact ((smooth i x).differentiableAt (by simp)).hasDerivAt


/-- Reflected band coordinate x = 1-v. The active branch uses p(q(v))=v
and the inactive branch is translation. -/
structure SweepBand (Φ : UnitCircle → ℝ) where
  a : ℝ
  b : ℝ
  ha : 0 < a
  hab : a < b
  hb : b < 1
  q : ℝ → ℝ
  phase : ℝ → ℝ
  matchesPhase : ∀ x ∈ uIcc a b, Φ x = phase x
  smooth : ∀ x ∈ uIcc a b, ContDiffAt ℝ ∞ q x
  law : (∃ f : ℝ → ℝ, ∀ x ∈ uIcc a b, HasDerivAt f (1-x) (q x) ∧
      phase =ᶠ[𝓝 x] fun t => f (q t) - (1-t)*q t) ∨
    (∀ x ∈ uIcc a b, q x = 1 ∧ phase =ᶠ[𝓝 x] fun t => t-1)
  d : C(UnitCircle,ℂ)
  u : ℝ → ℝ
  realCut : ∀ x : ℝ, d x = (u x : ℂ)
  cutoff : ContDiff ℝ ∞ u
  away : ∀ x ∈ Icc (0:ℝ) 1, x ∉ Ioo a b → u =ᶠ[𝓝 x] 0
  h : ℝ
  pos : 0 < h
  q₀ : ℝ

variable {Φ : UnitCircle → ℝ} (D : SweepBand Φ)

theorem SweepBand.speed {x : ℝ} (hx : x ∈ uIcc D.a D.b) :
    HasDerivAt D.phase (D.q x) x := by
  rcases D.law with ⟨f,hf⟩ | hi
  · obtain ⟨hf',he⟩ := hf x hx
    have hq := ((D.smooth x hx).differentiableAt (by simp)).hasDerivAt
    have hh := (hf'.comp x hq).sub (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).mul hq)
    apply HasDerivAt.congr_of_eventuallyEq _ he
    convert hh using 1 <;> first | rfl | (simp only [Pi.sub_apply]; ring)
  · obtain ⟨hq,he⟩ := hi x hx
    rw [hq]
    exact ((hasDerivAt_id' x).sub_const 1).congr_of_eventuallyEq he

theorem SweepBand.jet (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ f, Jet r C f ∧ f 0 = fun t : ℝ => D.d t := by
  let g := fun x : ℝ => (D.u x : ℂ)
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp D.cutoff
  have hz (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (ho : x ∉ Ioo D.a D.b) :
      g =ᶠ[𝓝 x] 0 := by
    filter_upwards [D.away x hx ho] with t ht
    simp [g,ht]
  obtain ⟨C,hc,j⟩ := cutoff_jet hg
    (hz 0 (by simp) (fun h => (not_lt.mpr D.ha.le) h.1))
    (hz 1 (by simp) (fun h => (not_lt.mpr D.hb.le) h.2)) r
  exact ⟨C,hc,_,j,by simp [g,D.realCut]⟩

def SweepBand.guarded (l : ℤ) :=
  ∀ x ∈ uIcc D.a D.b, |(l:ℝ)*(D.q x-D.q₀)| ≤ D.h/4

def SweepBand.tube (l : ℤ) (H : ℝ) (I : Set ℝ) : Set ℤ :=
  {n | ∃ y ∈ I, |(n:ℝ)/H - (y + l*D.q₀)| < D.h/2}

end Chirp
#print axioms Chirp.SweepBand.speed
#print axioms Chirp.SweepBand.jet
#print axioms Chirp.cutoff_jet
