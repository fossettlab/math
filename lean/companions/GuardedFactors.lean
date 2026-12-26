import LocalFactor

open MeasureTheory AddCircle Set Module Filter Topology
open scoped ContDiff
noncomputable section
namespace Chirp
namespace Expansion
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

/-- One pair of retained physical intervals and the common A.2 taper. -/
structure Guards (α : ℝ) where
  s : ℝ
  t : ℝ
  r : ℝ
  u : ℝ
  active : SaddleBand α s t
  st : s ≤ t
  hr : α < r
  ru : r ≤ u
  hu : u < 1

namespace Guards

variable {α : ℝ} (G : Guards α) {D : SweepBand (reflectedPhase α)}

def region := openBands α G.s G.t G.r G.u
def sharp := chirpSymbol (taper G.active.pos G.hr) α
def forward := forwardFactor G.active
def endpoint (n : ℕ) (H : ℝ) := chirpEndpoint α H n

lemma below : G.r < 1 := G.ru.trans_lt G.hu

/-- Sweep bands obtained directly from the open enlargements in A.2. -/
theorem active_band {h : ℝ} (hh : 0 < h) :
    ∃ D : SweepBand (reflectedPhase α), covers D G.region ∧
      D.a = 1-(G.t+α)/2 ∧ D.b = 1-G.s/2 ∧ D.h = h ∧ D.q₀ = ((G.s+G.t)/2)/α ∧
      (∀ x ∈ uIcc D.a D.b, D.q x = (1-x)/α) ∧
      ∀ {N : ℕ} (j : ZMod N), (j.val:ℝ)/N ∈ Icc G.s G.t → D.d (freq j) = 1 := by
  have hs := G.active.lo
  have ht := G.active.hi
  obtain ⟨D,l,r,dh,q₀,q,nodes⟩ := make_sweep (a := G.s/2) (b := (G.t+α)/2)
    G.active.pos (by linarith) (by linarith) G.st (by linarith)
    (by linarith [G.hr,G.below]) (.inl (by linarith)) hh
  refine ⟨D,?_,l,r,dh,q₀.trans (if_pos (by linarith [G.st])),?_,@nodes⟩
  · intro v hv
    left
    unfold insideBand at hv
    constructor <;> linarith [hv.1,hv.2]
  · intro x hx
    rw [uIcc_of_le D.hab.le] at hx
    exact (q x).trans (if_pos (by linarith [hx.1]))

theorem inactive_band {h : ℝ} (hh : 0 < h) :
    let a := (α*extraRadius α G.r+G.r)/2
    ∃ D : SweepBand (reflectedPhase α), covers D G.region ∧
      D.a = 1-(G.u+1)/2 ∧ D.b = 1-a ∧ D.h = h ∧ D.q₀ = 1 ∧
      (∀ x ∈ uIcc D.a D.b, D.q x = 1) ∧
      ∀ {N : ℕ} (j : ZMod N), (j.val:ℝ)/N ∈ Icc G.r G.u → D.d (freq j) = 1 := by
  intro a
  have lo : α < a := active_margin G.active.pos G.hr
  have ar : a < G.r := by unfold a; linarith [radius_lt G.active.pos G.hr]
  obtain ⟨D,l,r,dh,q₀,q,nodes⟩ := make_sweep (a := a) (b := (G.u+1)/2)
    G.active.pos (G.active.pos.trans lo) ar G.ru (by linarith [G.hu])
    (by linarith [G.hu]) (.inr lo) hh
  refine ⟨D,?_,l,r,dh,q₀.trans (if_neg (by linarith [G.ru])),?_,@nodes⟩
  · intro v hv
    right
    unfold insideBand at hv
    change v ∈ Ioo a ((G.u+1)/2)
    constructor <;> linarith [hv.1,hv.2]
  · intro x hx
    rw [uIcc_of_le D.hab.le] at hx
    exact (q x).trans (if_neg (by linarith [hx.2]))

/-- Each localized family retains its own rate. In particular, the estimates
for the leading errors are uniform even after differentiating the cutoff. -/
theorem factors (hD : covers D G.region) (n : ℕ) :
    SlowOn D G.forward (fun _ => 1) ∧
    SlowOn D (endpoint (α := α) n) (fun H => 1/Real.sqrt H) ∧
    SlowOn D (fun H => G.forward H - leadingGain α) (fun H => 1/H) ∧
    SlowOn D (fun H v => chirpEndpoint α H n v - endpointLead v / Real.sqrt H)
      (fun H => Real.sqrt H/H^2) := by
  obtain ⟨hs,hb⟩ := quadratic_factors G.active G.hr G.below G.hu n
  have sm H (hh : 1 ≤ H) v (hv : insideBand D v) := hs H (zero_lt_one.trans_le hh) v (hD v hv)
  have loc (v : ℝ) (hv : insideBand D v) : v ∈ Ioo (0:ℝ) 1 ∧ v ≠ α := by
    obtain h | h := (openBands_guard G.active G.hr G.hu).2.2.1 (hD v hv)
    · exact ⟨⟨h.1,h.2.trans (G.hr.trans G.below)⟩,h.2.ne⟩
    · exact ⟨⟨G.active.pos.trans h.1,h.2⟩,h.1.ne'⟩
  refine ⟨⟨fun _ _ => zero_le_one,fun H hh v hv => (sm H hh v hv).1,?_⟩,
    ⟨fun H _ => by positivity,fun H hh v hv => (sm H hh v hv).2,?_⟩,
    ⟨fun H hh => by positivity,fun H hh v hv => (sm H hh v hv).1.sub
      (bandGain_smooth (loc v hv).2 _),?_⟩,
    ⟨fun H _ => by positivity,fun H hh v hv => (sm H hh v hv).2.sub
      ((endpointLead_smooth (loc v hv).1).div_const _),?_⟩⟩
  all_goals
    intro i
    obtain ⟨C,hc,b⟩ := hb i
    refine ⟨C,hc,?_⟩
    intro H hh v hv
    obtain ⟨g,d,g',d'⟩ := b H hh v (hD v hv)
    simp only [forward,endpoint,mul_one,← mul_div_assoc]
    assumption

/-- All four derivative estimates on the full reflected period, including
both sides of the periodic seam. The derivative order and n are fixed. -/
theorem transferred (hD : covers D G.region) (n m : ℕ) :
    let size := fun (f : ℝ → ℂ) (x : ℝ) => ‖iteratedDeriv m (fun t : ℝ => gated D f t) x‖
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 1 ≤ H → ∀ x ∈ Icc (0:ℝ) 1,
      size (G.forward H) x ≤ C ∧
      size (chirpEndpoint α H n) x ≤ C / Real.sqrt H ∧
      size (G.forward H - leadingGain α) x ≤ C / H ∧
      size (fun v => chirpEndpoint α H n v - endpointLead v / Real.sqrt H) x ≤
        C * Real.sqrt H / H^2 := by
  intro size
  obtain ⟨f,d,r,s⟩ := G.factors hD n
  obtain ⟨A,ha,a⟩ := f.transfer m
  obtain ⟨B,hb,b⟩ := d.transfer m
  obtain ⟨C,hc,c⟩ := r.transfer m
  obtain ⟨E,he,e⟩ := s.transfer m
  refine ⟨A+B+C+E,by positivity,?_⟩
  intro H hh x hx
  refine ⟨(a H hh x hx).trans ?_,(b H hh x hx).trans ?_,(c H hh x hx).trans ?_,
    (e H hh x hx).trans ?_⟩
  all_goals simp only [← mul_div_assoc,mul_one]
  · linarith
  · exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)

end Guards
end Expansion
end Chirp

#print axioms Chirp.Expansion.Guards.active_band
#print axioms Chirp.Expansion.Guards.inactive_band
#print axioms Chirp.Expansion.Guards.factors
#print axioms Chirp.Expansion.Guards.transferred
