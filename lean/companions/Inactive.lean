import TapSampling

open scoped ContDiff
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Expansion

open Term

variable {a : ℝ → ℂ} {p f : ℝ → ℝ} {R δ b s t : ℝ} {N : ℕ}

/-- The constant is chosen before the frequency, alias and horizon. -/
theorem tap_mass (hp : ContDiff ℝ ∞ p) (ha : ContDiff ℝ ∞ a)
    (cut : ∀ x > R, a x = 0) (hd : 0 < δ) (L : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w T : ℝ, 1 ≤ T →
      (∀ x ∈ Icc 0 R, δ*T ≤ |p x-w|) → δ*T ≤ |w| →
      (∫ x in Ioi (0:ℝ), ‖amp p w a L x‖) +
      (∫ x in Ioi (0:ℝ), ‖refAmp (a 0) (ratio w) L x‖) ≤ M/T^L := by
  obtain ⟨C,hc,bd⟩ := compact_mass hp (Term.coeff a ha) L
    (isCompact_Icc (a := (0:ℝ)) (b := R)) hd
  refine ⟨C + ‖a 0‖*(2*Real.pi*δ)⁻¹^L,by positivity,?_⟩
  intro w T ht gap hw
  have ht' := zero_lt_one.trans_le ht
  have ne (x : ℝ) (hx : x ∈ Icc 0 R) : p x ≠ w :=
    sub_ne_zero.mp (abs_pos.mp (lt_of_lt_of_le (by positivity) (gap x hx)))
  have off (x : ℝ) (hx : R < x) : amp p w a L x = 0 :=
    (amp_zero (eventually_of_mem (lt_mem_nhds hx) fun y hy => cut y hy) p w L).eq_of_nhds
  rw [add_div]
  refine add_le_add (bd w T ht _ ?_ ?_) (exponential_mass _ _ _ (ratio_bound hd ht' hw))
  · exact amp_integrable hp ha cut ne L
  · intro x hx h
    have m : x ∈ Icc 0 R := ⟨hx.le,le_of_not_gt fun e => h (off x e)⟩
    exact ⟨m,gap x m,amp_stages hp ha L (ne x m)⟩

/-- The endpoint symbol is independent of the choice of band and gap. -/
def tapEndpoint (hp : ContDiff ℝ ∞ p) (ha : ContDiff ℝ ∞ a) (H : ℝ) (N : ℕ) :=
  endpointSymbol hp zero_smooth (Term.coeff a ha) (Term.coeff _ (profile_smooth (a 0)))
    (a 0) H N

def tapSymbol (a : ℝ → ℂ) (f : ℝ → ℝ) (H v : ℝ) :=
  (∑' n : ℕ, sample a f H v n) / (Real.sqrt H:ℂ)

/-- A.2 for a fixed smooth extension on an inactive band. L = N+1 ≥ 2.
The zero alias has no stationary contribution. -/
theorem inactive_expansion (hp : ContDiff ℝ ∞ p) (ha : ContDiff ℝ ∞ a)
    (hf : ∀ x : ℝ, HasDerivAt f (p x) x) (h0 : f 0 = 0) (p0 : p 0 = 0)
    (hR : 0 ≤ R) (cut : ∀ x > R, a x = 0) (range : ∀ x ∈ Icc 0 R, p x ∈ Icc 0 b)
    (hs : b < s) (ht : t < 1) (hn : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 0 < H → ∀ v ∈ Icc s t,
      ‖tapSymbol a f H v - tapEndpoint hp ha H N v‖ ≤ C*Real.sqrt H/H^(N+1) := by
  let δ := min (s-b) (1-t)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : 0 < δ/2 := by positivity
  obtain ⟨M,hm,bd⟩ := tap_mass hp ha cut hd' (N+1)
  refine ⟨4*M,by positivity,?_⟩
  intro H hh v hv
  have gap (z : ℤ) (x : ℝ) (hx : x ∈ Icc 0 R) :
      δ/2*weight z ≤ |p x-(v+z)| := by
    rw [show p x-(v+z) = -(v-p x+z) by ring,abs_neg]
    exact translate_gap hd ((min_le_left _ _).trans (sub_le_sub hv.1 (range x hx).2))
      (by have h : δ ≤ 1-t := min_le_right _ _; linarith [(range x hx).1,hv.2]) z
  have guard (z : ℤ) : δ/2*weight z ≤ |v+z| := by
    simpa only [p0,zero_sub,abs_neg] using gap z 0 ⟨le_rfl,hR⟩
  have ne (z : ℤ) (x : ℝ) (hx : x ∈ Icc 0 R) : p x ≠ v+z :=
    sub_ne_zero.mp (abs_pos.mp (lt_of_lt_of_le (by unfold weight; positivity) (gap z x hx)))
  have hw (z : ℤ) : v+z ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (by unfold weight; positivity) (guard z))
  have fc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have e := sampled_expansion a f ha.continuous fc h0 hh (tap_summable cut hh f v)
    hn hd' hm guard (tapSide hp ha hf h0 p0 hR cut H v N ne)
    (referenceSide H v N (a 0) hw) (fun _ => rfl)
    (fun _ => by change refProfile _ 0 = _; simp [refProfile])
    (fun z => bd _ _ (le_add_of_nonneg_right (abs_nonneg _)) (gap z) (guard z))
    (paired_mesh cut h0 hh v) 0 (fun z => by
      simpa only [ite_self,zero_add] using (tap_split hp ha hf h0 p0 hR cut H v N ne hw z))
  simp only [mul_zero,zero_add] at e
  exact e

lemma seam_guard (hs : 0 < s) (ht : t < 1) :
    ∃ U : Set ℝ, IsOpen U ∧ Icc s t ⊆ U ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ v ∈ U, ∀ z : ℤ, δ*weight z ≤ |v+z| := by
  let d := min (s/2) ((1-t)/2)
  have hd : 0 < d := by unfold d; positivity
  have l : d ≤ s/2 := min_le_left _ _
  have r : d ≤ (1-t)/2 := min_le_right _ _
  exact ⟨Ioo d (1-d),isOpen_Ioo,Icc_subset_Ioo (by linarith) (by linarith),
    d/2,by positivity,fun _ hv z => translate_gap hd hv.1.le hv.2.le z⟩

lemma off_seam {v : ℝ} (hv : 0 < v) (hv' : v < 1) (z : ℤ) : v+z ≠ 0 := by
  have h : 0 < min v (1-v) := by positivity
  exact abs_pos.mp (lt_of_lt_of_le (by unfold weight; positivity)
    (translate_gap h (min_le_left _ _) (by linarith [min_le_right v (1-v)]) z))

attribute [local fun_prop] ofReal_smooth

theorem tapEndpoint_smooth (hp : ContDiff ℝ ∞ p) (ha : ContDiff ℝ ∞ a)
    (p0 : p 0 = 0) {H v : ℝ} (hh : 0 < H) (hv : 0 < v) (hv' : v < 1) (N : ℕ) :
    ContDiffAt ℝ ∞ (tapEndpoint hp ha H N) v := by
  obtain ⟨U,hu,sub,δ,hd,g⟩ := seam_guard hv hv'
  have hm := sub (mem_Icc.mpr ⟨le_rfl,le_rfl⟩)
  apply contDiffAt_infty.mpr
  intro k
  let r := Real.exp (-1/H)
  have h : (1:ℂ) - r*tone v ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    have z := congrArg norm e
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      tone,osc_norm,mul_one] at z
    exact (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ)<0) hh)).ne z.symm
  have ref : ContDiffAt ℝ k (refTerm (a 0) r) v := by
    unfold refTerm
    simp only [div_eq_mul_inv]
    have hc : ContDiffAt ℝ k (fun w => 1 - r*tone w) v := by unfold tone oscillation; fun_prop
    exact contDiffAt_const.mul (hc.inv h)
  exact ((ref.div_const (Real.sqrt H:ℂ)).add
    (retained_smooth zero_smooth (Term.coeff _ (profile_smooth (a 0))) hd hu
      (by simpa only [zeroSpeed,zero_sub,abs_neg] using g) H N k hm)).sub
    (retained_smooth hp (Term.coeff a ha) hd hu
      (by simpa only [p0,zero_sub,abs_neg] using g) H N k hm)

/-- Uniform error in every fixed frequency derivative of the slow factor. -/
theorem tapEndpoint_rate (hp : ContDiff ℝ ∞ p) (ha : ContDiff ℝ ∞ a)
    (p0 : p 0 = 0) (hs : 0 < s) (ht : t < 1) (N k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 1 ≤ H → ∀ v ∈ Icc s t,
      ‖iteratedDeriv k (fun w => tapEndpoint hp ha H N w -
        refTerm (a 0) 1 w / Real.sqrt H) v‖ ≤ C*Real.sqrt H/H^2 := by
  obtain ⟨U,hu,sub,δ,hd,g⟩ := seam_guard hs ht
  exact endpoint_rate hp zero_smooth (Term.coeff a ha) (Term.coeff _ (profile_smooth (a 0)))
    (a 0) hd hu (by simpa only [p0,zero_sub,abs_neg] using g)
    (by simpa only [zeroSpeed,zero_sub,abs_neg] using g) isCompact_Icc sub
    (fun _ hv => tone_ne_one (off_seam (hs.trans_le hv.1) (hv.2.trans_lt ht))) N k

lemma amp_congr {a' : ℝ → ℂ} (e : a =ᶠ[𝓝 0] a') (p : ℝ → ℝ) (w : ℝ) (n : ℕ) :
    amp p w a n =ᶠ[𝓝 0] amp p w a' n := by
  induction n with
  | zero => exact e
  | succ n ih =>
    have eq : divideSpeed p w (amp p w a n) =ᶠ[𝓝 0] divideSpeed p w (amp p w a' n) := by
      filter_upwards [ih] with x hx
      simp only [divideSpeed,hx]
    filter_upwards [eq.deriv] with x hx
    simp only [amp,hx]

/-- Removing a cutoff which is one near zero leaves every endpoint coefficient unchanged. -/
theorem tapEndpoint_congr {a' : ℝ → ℂ} (hp : ContDiff ℝ ∞ p)
    (ha : ContDiff ℝ ∞ a) (ha' : ContDiff ℝ ∞ a') (p0 : p 0 = 0)
    (e : a =ᶠ[𝓝 0] a') (H : ℝ) (N : ℕ) {v : ℝ} (hv : 0 < v) (hv' : v < 1) :
    tapEndpoint hp ha H N v = tapEndpoint hp ha' H N v := by
  have eq (n : ℕ) : total p (boundary hp (Term.coeff a ha) n) v =
      total p (boundary hp (Term.coeff a' ha') n) v := by
    unfold total
    apply integral_congr_ae
    filter_upwards with z
    have ne : p 0 ≠ v+z := by rw [p0]; exact Ne.symm (off_seam hv hv' z)
    rw [← amp_germ hp ha n ne,← amp_germ hp ha' n ne]
    simp only [divideSpeed,(amp_congr e p (v+z) n).eq_of_nhds]
  simp only [tapEndpoint,endpointSymbol,retained,eq,e.eq_of_nhds]

end Expansion
end Chirp
#print axioms Chirp.Expansion.tap_mass
#print axioms Chirp.Expansion.inactive_expansion
#print axioms Chirp.Expansion.tapEndpoint_smooth
#print axioms Chirp.Expansion.tapEndpoint_rate
#print axioms Chirp.Expansion.tapEndpoint_congr
