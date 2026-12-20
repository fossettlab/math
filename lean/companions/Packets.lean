import Separation
open MeasureTheory AddCircle Set Module
open scoped InnerProductSpace ContDiff
noncomputable section
namespace Chirp
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

open SweepBand
variable {Φ : UnitCircle → ℝ}

/-- Fixed A.1 data for one translated interval, independent of H. -/
structure GroupData (Φ : UnitCircle → ℝ) where
  band : SweepBand Φ
  label : ℤ
  guarded : band.guarded label
  I : Set ℝ

namespace GroupData
variable (A B : GroupData Φ)

def window : Set ℝ :=
  {x | ∃ y ∈ A.I, |x - (y + A.label*A.band.q₀)| < A.band.h/2}

def separated := Disjoint A.window B.window ∨
  Disjoint (Ioo A.band.a A.band.b) (Ioo B.band.a B.band.b)

structure Sample (H : ℝ) where
  N : ℕ
  nz : NeZero N
  size : (N:ℝ) ≤ H
  a : ℤ
  sites : ∀ s ∈ Finset.Ico a (a+N), (s:ℝ)/H ∈ A.I
  J : Finset (ZMod N)
  nodes : ∀ j : J, A.band.d (freq j.val) = 1

attribute [instance] Sample.nz

def Sample.map {A : GroupData Φ} {H : ℝ} (s : A.Sample H) (hm : Measurable Φ) :
    Amplitudes s.J →ₗᵢ[ℂ] Lattice := packetMap hm H A.label s.a s.J

lemma inside {x : UnitCircle} (hx : x ∈ A.band.live) :
    (equivIco 1 0 x).val ∈ Ioo A.band.a A.band.b := by
  by_contra h
  have hi := (equivIco 1 0 x).property
  simp only [zero_add,mem_Ico] at hi
  have e := (A.band.away _ ⟨hi.1,hi.2.le⟩ h).eq_of_nhds
  have f := A.band.realCut (equivIco 1 0 x).val
  rw [coe_equivIco,e] at f
  exact hx (by simpa using f)

def project (time : Bool) (H : ℝ) : Lattice → Lattice :=
  if time then timeMask (A.band.tube A.label H A.I) else A.band.filterBand

lemma contract (time : Bool) (H : ℝ) (y : Lattice) :
    ‖A.project time H y‖ ≤ ‖y‖ := by
  cases time
  · exact A.band.filter_norm _
  · exact mask_norm _ _

lemma orthogonal (sep : A.separated B) :
    ∃ time : Bool, ∀ H x y, ⟪A.project time H x,B.project time H y⟫_ℂ = 0 := by
  rcases sep with hs | hs
  · refine ⟨true,fun H => mask_orthogonal ?_⟩
    exact Set.disjoint_left.mpr fun n hn hm =>
      Set.disjoint_left.mp hs (show (n:ℝ)/H ∈ A.window from hn) hm
  · refine ⟨false,fun _ => A.band.filter_orthogonal B.band ?_⟩
    exact Set.disjoint_left.mpr fun _ hx hy =>
      Set.disjoint_left.mp hs (A.inside hx) (B.inside hy)

lemma rate {H C : ℝ} (hh : 1 ≤ H) (hc : 0 ≤ C) {K : ℕ} (hk : H ≤ (K:ℝ)^2)
    (p : ℕ) : allowance K (2*p) C ≤ (8*2^(2*p+1)*C)/H^p := by
  unfold allowance
  rw [pow_mul,← mul_div_assoc]
  have h : 0 < H := by linarith
  rw [show 2 * (4 * (2^(2*p+1)*C)) = 8*2^(2*p+1)*C by ring]
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos h p) (pow_le_pow_left₀ h.le hk p)


theorem localize (hm : Measurable Φ) (time : Bool) {p : ℕ} (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 1 ≤ H → ∀ K : ℕ, 0 < K → H ≤ (K:ℝ)^2 →
    ∀ s : A.Sample H, Localized (s.map hm) (A.project time H) K (C/H^p) := by
  cases time
  · obtain ⟨C,hc,h⟩ := A.band.frequency hm hp
    refine ⟨8*2^(2*p+1)*C,by positivity,?_⟩
    intro H hh K hk hs s
    obtain ⟨R,r,e⟩ := h H K hk A.label s.a s.J s.nodes
    exact ⟨R,r,fun x hx => (e x hx).trans
      (mul_le_mul_of_nonneg_right (rate hh hc hs p) (norm_nonneg _))⟩
  · obtain ⟨C,L,hc,hl,h⟩ := A.band.position hm A.guarded hp
    refine ⟨8*2^(2*p+1)*C + 2*L,by positivity,?_⟩
    intro H hh K hk hs s
    obtain ⟨R,r,e⟩ := h H hh K hk s.size s.a A.I s.sites s.J s.nodes
    refine ⟨R,r,fun x hx => (e x hx).trans ?_⟩
    rw [add_div]
    exact mul_le_mul_of_nonneg_right (add_le_add (rate hh hc hs p) le_rfl) (norm_nonneg _)

theorem almost_orthogonal (hm : Measurable Φ) (sep : A.separated B) {p : ℕ} (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 1 ≤ H → ∀ K : ℕ, 0 < K → H ≤ (K:ℝ)^2 →
    ∀ (s : A.Sample H) (t : B.Sample H) (G : Amplitudes t.J →ₗ[ℂ] Amplitudes s.J),
    (∀ u v, ⟪u,G v⟫_ℂ = ⟪s.map hm u,t.map hm v⟫_ℂ) →
    ∃ R E : Amplitudes t.J →ₗ[ℂ] Amplitudes s.J, G = R + E ∧
      finrank ℂ R.range ≤ 8*K ∧ ∀ v, ‖E v‖ ≤ C/H^p * ‖v‖ := by
  obtain ⟨time,orth⟩ := A.orthogonal B sep
  obtain ⟨C,hc,f⟩ := A.localize hm time hp
  obtain ⟨D,hd,g⟩ := B.localize hm time hp
  refine ⟨C+D,by positivity,?_⟩
  intro H hh K hk hs s t G gram
  have hH : 0 < H := by linarith
  obtain ⟨U,ru,u⟩ := f H hh K hk hs s
  obtain ⟨V,rv,v⟩ := g H hh K hk hs t
  obtain ⟨R,E,eq,r,e⟩ := cross_gram _ _ G gram _ _ (orth H) (A.contract time H)
    U V (e := C/H^p) (f := D/H^p) (by positivity) (by positivity) u v
  exact ⟨R,E,eq,by omega,by rw [add_div]; exact e⟩


def gramMap {A B : GroupData Φ} {H : ℝ} (hm : Measurable Φ)
    (s : A.Sample H) (t : B.Sample H) : Amplitudes t.J →ₗ[ℂ] Amplitudes s.J :=
  (ContinuousLinearMap.adjoint (s.map hm).toContinuousLinearMap).toLinearMap.comp
    (t.map hm).toLinearMap

theorem cross_bound (hm : Measurable Φ) (sep : A.separated B) {p : ℕ} (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 1 ≤ H →
    ∀ (s : A.Sample H) (t : B.Sample H),
    ∃ R E : Amplitudes t.J →ₗ[ℂ] Amplitudes s.J, gramMap hm s t = R + E ∧
      (finrank ℂ R.range : ℝ) ≤ 8*(Real.sqrt H+1) ∧ ∀ v, ‖E v‖ ≤ C/H^p * ‖v‖ := by
  obtain ⟨C,hc,h⟩ := A.almost_orthogonal B hm sep hp
  refine ⟨C,hc,?_⟩
  intro H hh s t
  have hH : 0 < H := by linarith
  have hk := Nat.le_ceil (Real.sqrt H)
  have hs : H ≤ (⌈Real.sqrt H⌉₊:ℝ)^2 :=
    (Real.sq_sqrt hH.le).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hk _)
  obtain ⟨R,E,eq,r,e⟩ := h H hh _ (by positivity) hs s t (gramMap hm s t)
    (fun u v => ContinuousLinearMap.adjoint_inner_right (s.map hm).toContinuousLinearMap u
      (t.map hm v))
  refine ⟨R,E,eq,?_,e⟩
  have h' : (finrank ℂ R.range : ℝ) ≤ 8*(⌈Real.sqrt H⌉₊:ℝ) := by exact_mod_cast r
  linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg H)]

end GroupData
#print axioms Chirp.GroupData.cross_bound
#print axioms Chirp.GroupData.localize
#print axioms Chirp.GroupData.almost_orthogonal
end Chirp
