import Moving

open scoped ContDiff
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Expansion

open Term

/-- Active frequencies need separation only for nonzero aliases. -/
theorem nonzero_gap {s t v y : ℝ}
    (hv : v ∈ Icc s t) (hy : y ∈ Icc (0:ℝ) 1) {z : ℤ} (hz : z ≠ 0) :
    min s (1-t)/2 * weight z ≤ |y-(v+z)| := by
  let δ := min s (1-t)
  have h : δ ≤ s := min_le_left _ _
  have h' : δ ≤ 1-t := min_le_right _ _
  have small : 0 ≤ 2-δ := by linarith [hv.1,hv.2]
  change δ/2 * (1+|(z:ℝ)|) ≤ _
  rcases lt_or_gt_of_ne hz with l | r
  · have m : (z:ℝ) ≤ -1 := by exact_mod_cast (by omega : z ≤ -1)
    rw [abs_of_neg (by linarith : (z:ℝ)<0)]
    apply le_trans _ (le_abs_self _)
    nlinarith [hy.1,hv.2,mul_nonneg small (by linarith : 0 ≤ -(z:ℝ)-1)]
  · have m : (1:ℝ) ≤ z := by exact_mod_cast (by omega : 1 ≤ z)
    rw [abs_of_pos (by linarith : (0:ℝ)<z)]
    apply le_trans _ (neg_le_abs _)
    nlinarith [hy.2,hv.1,mul_nonneg small (by linarith : 0 ≤ (z:ℝ)-1)]

/-- The uncut amplitude is a. At the zero alias only, A is the complementary
amplitude left after removing a neighborhood of every stationary point. -/
structure ActiveCut (p : ℝ → ℝ) (a : ℝ → ℂ) (A : ℝ × ℝ → ℂ) (R s t : ℝ) : Prop where
  speed : ContDiff ℝ ∞ p
  p0 : p 0 = 0
  smooth : ContDiff ℝ ∞ a
  cut : ∀ x > R, a x = 0
  range : ∀ x ∈ Icc 0 R, p x ∈ Icc 0 1
  lo : 0 < s
  hi : t < 1
  joint : ContDiff ℝ ∞ A
  supp : ∀ x ∉ Icc (-R) R, ∀ v, A (x,v) = 0
  hole : ∀ y : ℝ × ℝ, p y.1 = y.2 → A =ᶠ[𝓝 y] 0
  edge : ∀ v ∈ Icc s t, slice A v =ᶠ[𝓝 0] a

def piece (a : ℝ → ℂ) (A : ℝ × ℝ → ℂ) (v : ℝ) (z : ℤ) : ℝ → ℂ :=
  if z = 0 then slice A v else a

def interiorPart (a : ℝ → ℂ) (A : ℝ × ℝ → ℂ) (f : ℝ → ℝ) (H v : ℝ) :=
  half (aliasPhase H f v) (a - slice A v)

namespace ActiveCut
variable {p f : ℝ → ℝ} {a : ℝ → ℂ} {A : ℝ × ℝ → ℂ} {R s t v : ℝ}
    (D : ActiveCut p a A R s t)

include D

lemma margin_pos : 0 < min s (1-t) := lt_min D.lo (sub_pos.mpr D.hi)

lemma guard (hv : v ∈ Icc s t) (z : ℤ) :
    min s (1-t)/2 * weight z ≤ |v+z| :=
  translate_gap D.margin_pos
    ((min_le_left _ _).trans hv.1) (by linarith [hv.2,min_le_right s (1-t)]) z

lemma near (hv : v ∈ Icc s t) (z : ℤ) : piece a A v z =ᶠ[𝓝 0] a := by
  unfold piece
  split
  · exact D.edge v hv
  · exact EventuallyEq.rfl

lemma off (v : ℝ) (x : ℝ) (hx : R < x) : slice A v x = 0 :=
  D.supp x (fun m => hx.not_ge m.2) v

lemma outside (hv : v ∈ Icc s t) {z : ℤ} (hz : z ≠ 0) (x : ℝ) (hx : x ∈ Icc 0 R) :
    p x ≠ v+z :=
  sub_ne_zero.mp (abs_pos.mp (lt_of_lt_of_le
    (mul_pos (half_pos D.margin_pos) (by unfold weight; positivity))
    (nonzero_gap hv (D.range x hx) hz)))

lemma chain (hf : ∀ x : ℝ, HasDerivAt f (p x) x) (h0 : f 0 = 0)
    (hv : v ∈ Icc s t) (H : ℝ) (L : ℕ) (z : ℤ) :
    Chain H (aliasPhase H f (v+z)) (amp p (v+z) (piece a A v z))
      (fun n => divideSpeed p (v+z) (amp p (v+z) (piece a A v z) n)) L := by
  by_cases hz : z = 0
  · subst z
    simp only [piece,if_true,Int.cast_zero,add_zero]
    apply tap_chain_away D.speed (slice_smooth D.joint v) hf h0 (D.off v)
    intro x _
    by_cases he : p x = v
    · exact Or.inr (slice_zero (D.hole (x,v) he))
    exact Or.inl he
  rw [piece,if_neg hz]
  exact tap_chain D.speed D.smooth hf h0 D.cut (D.outside hv hz) H L

def side (hf : ∀ x : ℝ, HasDerivAt f (p x) x) (h0 : f 0 = 0)
    (hv : v ∈ Icc s t) (H : ℝ) (N : ℕ) : Side H v N where
  p := p
  smooth := D.speed
  origin := D.p0
  a := Term.coeff a D.smooth
  φ z := aliasPhase H f (v+z)
  B z := amp p (v+z) (piece a A v z)
  Q z j := divideSpeed p (v+z) (amp p (v+z) (piece a A v z) j)
  chain z := D.chain hf h0 hv H (N+1) z
  germ z j _ := by
    have ne : p 0 ≠ v+z := by
      rw [D.p0]
      exact Ne.symm (off_seam (D.lo.trans_le hv.1) (hv.2.trans_lt D.hi) z)
    rw [← amp_germ D.speed D.smooth j ne]
    simp only [divideSpeed,(amp_congr (D.near hv z) p (v+z) j).eq_of_nhds]

/-- The moving zero alias has weight one. All other aliases use the
fixed-amplitude estimate with its full summable power of the weight. -/
theorem mass (L : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v ∈ Icc s t, ∀ z : ℤ,
      (∫ x in Ioi (0:ℝ), ‖amp p (v+z) (piece a A v z) L x‖) +
      (∫ x in Ioi (0:ℝ), ‖refAmp (a 0) (ratio (v+z)) L x‖) ≤ M/weight z^L := by
  let δ := min s (1-t)/2
  have hd : 0 < δ := half_pos D.margin_pos
  obtain ⟨C,hc,b⟩ := tap_mass D.speed D.smooth D.cut hd L
  obtain ⟨E,_,e⟩ := moving_mass D.speed D.joint D.hole isCompact_Icc D.supp
    (isCompact_Icc (a := s) (b := t)) L
  let B := ‖a 0‖*(2*Real.pi*δ)⁻¹^L
  refine ⟨max C (E+B),hc.trans (le_max_left _ _),?_⟩
  intro w hw z
  by_cases hz : z = 0
  · subst z
    have g : δ*1 ≤ |w| := by simpa [weight] using D.guard hw 0
    have r := exponential_mass (a 0) _ L (ratio_bound hd one_pos g)
    simp only [piece,if_true,weight,Int.cast_zero,abs_zero,add_zero,one_pow,div_one]
    exact (add_le_add (e w hw) (by simpa only [B,one_pow,div_one] using r :
      (∫ x in Ioi (0:ℝ), ‖refAmp (a 0) (ratio w) L x‖) ≤ B)).trans (le_max_right _ _)
  rw [piece,if_neg hz]
  have wt : 1 ≤ weight z := le_add_of_nonneg_right (abs_nonneg _)
  exact (b _ _ wt (fun x hx => nonzero_gap hw (D.range x hx) hz)
    (D.guard hw z)).trans (div_le_div_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (zero_le_one.trans wt) _))

lemma split (hf : ∀ x : ℝ, HasDerivAt f (p x) x) (h0 : f 0 = 0)
    (hv : v ∈ Icc s t) (H : ℝ) (N : ℕ) (hw : ∀ z : ℤ, v+z ≠ 0) (z : ℤ) :
    aliasIntegral H (difference a f H v) z =
      (if z = 0 then interiorPart a A f H v else 0) +
        ((D.side hf h0 hv H N).main z - (referenceSide H v N (a 0) hw).main z) := by
  have fc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hi := compact_half_integrable D.smooth.continuous.continuousOn D.cut
  rw [alias_split hi fc]
  have e : refAmp (a 0) (ratio (v+z)) 0 = refProfile (a 0) := by
    funext x
    simp [refAmp,refProfile]
  change _ = _ + (half (aliasPhase H f (v+z)) (piece a A v z) -
    half (fun x => H*(-2*Real.pi*(v+z))*x) (refAmp (a 0) (ratio (v+z)) 0))
  rw [e]
  by_cases hz : z = 0
  · subst z
    simp only [if_true,piece,Int.cast_zero,add_zero,interiorPart]
    have ia := compact_half_integrable (slice_smooth D.joint v).continuous.continuousOn (D.off v)
    have c : Continuous (aliasPhase H f v) := by unfold aliasPhase; fun_prop
    unfold half
    simp only [Pi.sub_apply,sub_mul]
    rw [integral_sub (half_int hi c.continuousOn) (half_int ia c.continuousOn)]
    ring
  simp [piece,hz]

theorem expansion (hf : ∀ x : ℝ, HasDerivAt f (p x) x) (h0 : f 0 = 0)
    {N : ℕ} (hn : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 0 < H → ∀ v ∈ Icc s t,
      ‖tapSymbol a f H v - ((Real.sqrt H:ℂ) * interiorPart a A f H v +
        tapEndpoint D.speed D.smooth H N v)‖ ≤ C*Real.sqrt H/H^(N+1) := by
  obtain ⟨M,hm,bd⟩ := D.mass (N+1)
  refine ⟨4*M,by positivity,?_⟩
  intro H hh v hv
  have hd : 0 < min s (1-t)/2 := half_pos D.margin_pos
  have hw := off_seam (D.lo.trans_le hv.1) (hv.2.trans_lt D.hi)
  exact sampled_expansion a f D.smooth.continuous
    (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt) h0 hh
    (tap_summable D.cut hh f v) hn hd hm (D.guard hv)
    (D.side hf h0 hv H N) (referenceSide H v N (a 0) hw) (fun _ => rfl)
    (fun _ => by change refProfile _ 0 = _; simp [refProfile]) (bd v hv)
    (paired_mesh D.cut h0 hh v) _ (D.split hf h0 hv H N hw)

end ActiveCut

end Expansion
end Chirp
#print axioms Chirp.Expansion.nonzero_gap
#print axioms Chirp.Expansion.ActiveCut.chain
#print axioms Chirp.Expansion.ActiveCut.mass
#print axioms Chirp.Expansion.ActiveCut.split
#print axioms Chirp.Expansion.ActiveCut.expansion
