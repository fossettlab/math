import Mass
import Aliases

open scoped ContDiff
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Expansion

open Term

variable {a : ℝ → ℂ} {p f : ℝ → ℝ} {w H R : ℝ}

/-- The physical quotient, with the factor 2πi included at every step. -/
def divideSpeed (p : ℝ → ℝ) (w : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  g x * (2*Real.pi*Complex.I)⁻¹ * ((p x : ℂ)-w)⁻¹

def amp (p : ℝ → ℝ) (w : ℝ) (a : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => a
  | n+1 => fun x => -deriv (divideSpeed p w (amp p w a n)) x

lemma amp_zero {x : ℝ} (h : a =ᶠ[𝓝 x] 0) (p : ℝ → ℝ) (w : ℝ) (n : ℕ) :
    amp p w a n =ᶠ[𝓝 x] 0 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have e : divideSpeed p w (amp p w a n) =ᶠ[𝓝 x] 0 := by
      filter_upwards [ih] with y hy
      simp [divideSpeed,hy]
    filter_upwards [e.deriv] with y hy
    simp [amp,hy]

lemma amp_stages (hp : ContDiff ℝ ∞ p) (ha : ContDiff ℝ ∞ a)
    (n : ℕ) {x : ℝ} (hne : p x ≠ w) :
    amp p w a n x = (stages hp (Term.coeff a ha) n).val p x w := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have e : divideSpeed p w (amp p w a n) =ᶠ[𝓝 x]
        fun y => (boundary hp (Term.coeff a ha) n).val p y w := by
      filter_upwards [hp.continuous.continuousAt.eventually_ne hne] with y hy
      simp only [divideSpeed,ih hy,boundary,scalar,val]
    simp only [amp,e.deriv_eq,(recurrence hp (Term.coeff a ha) n hne).deriv,neg_neg]

lemma amp_germ (hp : ContDiff ℝ ∞ p) (ha : ContDiff ℝ ∞ a)
    (n : ℕ) {x : ℝ} (hne : p x ≠ w) :
    divideSpeed p w (amp p w a n) x = (boundary hp (Term.coeff a ha) n).val p x w := by
  simp only [divideSpeed,amp_stages hp ha n hne,boundary,scalar,val]

lemma compact_half_integrable {g : ℝ → ℂ} (hc : ContinuousOn g (Icc 0 R))
    (hz : ∀ x > R, g x = 0) : IntegrableOn g (Ioi 0) := by
  have hi : Integrable ((Icc 0 R).indicator g) :=
    (integrable_indicator_iff measurableSet_Icc).mpr hc.integrableOn_Icc
  apply hi.integrableOn.congr_fun _ measurableSet_Ioi
  intro x hx
  rcases le_or_gt x R with h | h
  · exact indicator_of_mem (mem_Icc.mpr ⟨(mem_Ioi.mp hx).le,h⟩) g
  rw [indicator_of_notMem (fun e : x ∈ Icc 0 R => h.not_ge e.2),hz x h]

lemma amp_integrable_away (hp : ContDiff ℝ ∞ p) (ha : ContDiff ℝ ∞ a)
    (cut : ∀ x > R, a x = 0)
    (guard : ∀ x ∈ Icc 0 R, p x ≠ w ∨ a =ᶠ[𝓝 x] 0) (n : ℕ) :
    IntegrableOn (amp p w a n) (Ioi 0) := by
  apply compact_half_integrable (R := R)
  · intro x hx
    apply ContinuousAt.continuousWithinAt
    rcases guard x hx with ne | hz
    swap
    · exact continuousAt_const.congr (amp_zero hz p w n).symm
    apply (has_du hp (stages hp (Term.coeff a ha) n) ne).continuousAt.congr
    filter_upwards [hp.continuous.continuousAt.eventually_ne ne] with y hy
    exact (amp_stages hp ha n hy).symm
  · intro x hx
    exact (amp_zero (eventually_of_mem (lt_mem_nhds hx) fun y hy => cut y hy) p w n).eq_of_nhds

lemma amp_integrable (hp : ContDiff ℝ ∞ p) (ha : ContDiff ℝ ∞ a)
    (cut : ∀ x > R, a x = 0) (gap : ∀ x ∈ Icc 0 R, p x ≠ w) (n : ℕ) :
    IntegrableOn (amp p w a n) (Ioi 0) :=
  amp_integrable_away hp ha cut (fun x hx => Or.inl (gap x hx)) n

def aliasPhase (H : ℝ) (f : ℝ → ℝ) (w x : ℝ) := 2*Real.pi*H*(f x - w*x)

/-- A zero of the speed is harmless if the amplitude vanishes in a neighborhood. -/
theorem tap_chain_away (hp : ContDiff ℝ ∞ p) (ha : ContDiff ℝ ∞ a)
    (hf : ∀ x : ℝ, HasDerivAt f (p x) x) (h0 : f 0 = 0)
    (cut : ∀ x > R, a x = 0)
    (guard : ∀ x ∈ Icc 0 R, p x ≠ w ∨ a =ᶠ[𝓝 x] 0) (H : ℝ) (N : ℕ) :
    Chain H (aliasPhase H f w) (amp p w a)
      (fun n => divideSpeed p w (amp p w a n)) N := by
  have safe (x : ℝ) (hx : x ∈ Ici (0:ℝ)) : p x ≠ w ∨ a =ᶠ[𝓝 x] 0 := by
    rcases le_or_gt x R with h | h
    · exact guard x ⟨hx,h⟩
    exact Or.inr (eventually_of_mem (lt_mem_nhds h) fun y hy => cut y hy)
  have off (x : ℝ) (hx : R < x) (n : ℕ) : divideSpeed p w (amp p w a n) x = 0 := by
    have e : a =ᶠ[𝓝 x] 0 := eventually_of_mem (lt_mem_nhds hx) fun y hy => cut y hy
    simp [divideSpeed,(amp_zero e p w n).eq_of_nhds]
  refine ⟨by simp [aliasPhase,h0],?_,?_,?_,?_⟩
  · exact fun n _ => amp_integrable_away hp ha cut guard n
  · intro x hx
    refine ⟨2*Real.pi*(p x-w),?_,?_⟩
    · apply ((hf x).sub ((hasDerivAt_id' x).const_mul w)).const_mul (2*Real.pi*H) |>.congr_deriv
      ring
    intro n _
    rcases safe x hx with ne | hz
    · have nz : (p x : ℂ)-w ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne)
      unfold divideSpeed
      push_cast
      have pi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hi := Complex.I_ne_zero
      field_simp
    simp [divideSpeed,(amp_zero hz p w n).eq_of_nhds]
  · intro n _ x hx
    rcases safe x hx with ne | hz
    · rw [amp_stages hp ha _ ne]
      apply (recurrence hp _ n ne).congr_of_eventuallyEq
      filter_upwards [hp.continuous.continuousAt.eventually_ne ne] with y hy
      exact amp_germ hp ha n hy
    rw [(amp_zero hz p w (n+1)).eq_of_nhds,Pi.zero_apply,neg_zero]
    apply (hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq
    filter_upwards [amp_zero hz p w n] with y hy
    simp [divideSpeed,hy]
  · intro n _
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop R] with x hx
    simp [off x hx n]

theorem tap_chain (hp : ContDiff ℝ ∞ p) (ha : ContDiff ℝ ∞ a)
    (hf : ∀ x : ℝ, HasDerivAt f (p x) x) (h0 : f 0 = 0)
    (cut : ∀ x > R, a x = 0) (gap : ∀ x ∈ Icc 0 R, p x ≠ w) (H : ℝ) (N : ℕ) :
    Chain H (aliasPhase H f w) (amp p w a)
      (fun n => divideSpeed p w (amp p w a n)) N :=
  tap_chain_away hp ha hf h0 cut (fun x hx => Or.inl (gap x hx)) H N

def zeroSpeed : ℝ → ℝ := fun _ => 0
lemma zero_smooth : ContDiff ℝ ∞ zeroSpeed := contDiff_const

def refProfile (c : ℂ) (x : ℝ) := c * Real.exp (-x)
lemma profile_smooth (c : ℂ) : ContDiff ℝ ∞ (refProfile c) :=
  contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_id.neg.exp))

def ratio (w : ℝ) : ℂ := (Complex.I * ((-2*Real.pi*w : ℝ):ℂ))⁻¹

/-- The exponential reference has the same symbolic recurrence as the taps. -/
theorem reference_germ (c : ℂ) (hw : w ≠ 0) (n : ℕ) (x : ℝ) :
    refAmp c (ratio w) (n+1) x =
      (boundary zero_smooth (Term.coeff _ (profile_smooth c)) n).val zeroSpeed x w := by
  let b := Term.coeff _ (profile_smooth c)
  have edge (j : ℕ) (y : ℝ)
      (ih : refAmp c (ratio w) j y = (stages zero_smooth b j).val zeroSpeed y w) :
      refAmp c (ratio w) (j+1) y = (boundary zero_smooth b j).val zeroSpeed y w := by
    simp only [boundary,scalar,val,← ih,refAmp,zeroSpeed,pow_succ,ratio]
    push_cast
    rw [show Complex.I * (-2 * (Real.pi:ℂ) * w) =
        2 * Real.pi * Complex.I * (0-w) by ring,mul_inv]
    ring
  apply edge
  induction n generalizing x with
  | zero => simp [refAmp,b,stages,val,refProfile]
  | succ n ih =>
    have h := recurrence zero_smooth b n (u := x) (w := w) (Ne.symm hw)
    have g := ((hasDerivAt_id' x).neg.exp.ofReal_comp).const_mul (c * ratio w ^ (n+1))
    have e : HasDerivAt (refAmp c (ratio w) (n+1)) (-refAmp c (ratio w) (n+1) x) x := by
      unfold refAmp
      simpa using g
    exact neg_injective (e.unique (h.congr_of_eventuallyEq
      (Eventually.of_forall fun y => edge n y (ih y))))

theorem ratio_bound {δ T : ℝ} (hd : 0 < δ) (ht : 0 < T) (hg : δ*T ≤ |w|) :
    ‖ratio w‖ ≤ (2*Real.pi*δ)⁻¹/T := by
  rw [ratio,norm_inv,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos Real.pi_pos,
    div_eq_mul_inv,← mul_inv,mul_assoc (2*Real.pi)]
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2*Real.pi))

def referenceSide (H v : ℝ) (N : ℕ) (c : ℂ) (hw : ∀ z : ℤ, v+z ≠ 0) : Side H v N where
  p := zeroSpeed
  smooth := zero_smooth
  origin := rfl
  a := Term.coeff _ (profile_smooth c)
  φ z x := H*(-2*Real.pi*(v+z))*x
  B z := refAmp c (ratio (v+z))
  Q z j := refAmp c (ratio (v+z)) (j+1)
  chain z := reference_chain c H (v+z) (hw z) (N+1)
  germ z j _ := reference_germ c (hw z) j 0

def tapSide (hp : ContDiff ℝ ∞ p) (ha : ContDiff ℝ ∞ a)
    (hf : ∀ x : ℝ, HasDerivAt f (p x) x) (h0 : f 0 = 0) (p0 : p 0 = 0)
    (hR : 0 ≤ R) (cut : ∀ x > R, a x = 0)
    (H v : ℝ) (N : ℕ) (gap : ∀ z : ℤ, ∀ x ∈ Icc 0 R, p x ≠ v+z) : Side H v N where
  p := p
  smooth := hp
  origin := p0
  a := Term.coeff a ha
  φ z := aliasPhase H f (v+z)
  B z := amp p (v+z) a
  Q z j := divideSpeed p (v+z) (amp p (v+z) a j)
  chain z := tap_chain hp ha hf h0 cut (gap z) H (N+1)
  germ z j _ := amp_germ hp ha j (gap z 0 ⟨le_rfl,hR⟩)

end Expansion
end Chirp
#print axioms Chirp.Expansion.amp_stages
#print axioms Chirp.Expansion.tap_chain_away
#print axioms Chirp.Expansion.tap_chain
#print axioms Chirp.Expansion.reference_germ
#print axioms Chirp.Expansion.ratio_bound
