import ChirpFactors

open scoped ContDiff
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Expansion

open scoped Classical

/-- Fourier coefficient with the sign used for the auxiliary index in A.2. -/
def lagCoeff (F : ℝ → ℂ) (l : ℤ) :=
  ∫ v in Ioc (0:ℝ) 1, F v * oscillation (2*Real.pi*l*v)

def returnSymbol (α : ℝ) (k : ℕ) (c : ℝ → ℂ) (H v : ℝ) :=
  c v * sweepUnit α H v ^ (-(k:ℤ))

/-- Here k = j-1. At k = 0 retain all positive physical lags through 2H.
Otherwise the correction occupies only the additional lags H+1 through 2H. -/
def keepLag (H k : ℕ) (l : ℤ) : Prop :=
  -(H:ℤ) ≤ l ∧ l < (if k = 0 then (H:ℤ) else 0)

/-- A smooth correction supported in [a,b] inside the frequency interval.
For k > 0 require b inside the sweep and k q(b) < 1. -/
structure ReturnBand (α : ℝ) (k : ℕ) (c : ℝ → ℂ) (a b : ℝ) : Prop where
  pos : 0 < α
  lo : 0 < a
  hi : b < 1
  smooth : ContDiff ℝ ∞ c
  supp : ∀ v ∉ Icc a b, c v = 0
  active : k ≠ 0 → b < α ∧ k*b < α

namespace ReturnBand
variable {α a b : ℝ} {c : ℝ → ℂ} {k H : ℕ} (D : ReturnBand α k c a b)

include D

lemma off {x : ℝ} (hx : x ∉ Icc a b) : c =ᶠ[𝓝 x] 0 :=
  eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hx) fun y hy => D.supp y hy

lemma phase (M v : ℝ) : returnSymbol α k c M v =
    c v * oscillation (2*Real.pi*M*quadratic (k/α) v) := by
  by_cases h : v ∈ Icc a b
  · by_cases hz : k = 0
    · simp [returnSymbol,hz,quadratic,oscillation]
    have hv := h.2.trans_lt (D.active hz).1
    rw [returnSymbol,sweepUnit,if_pos hv,SaddleBand.carrier,oscillation,oscillation,
      ← Complex.exp_int_mul]
    congr 2
    unfold quadratic
    push_cast
    ring
  simp [returnSymbol,D.supp v h]

theorem coefficient (hH : 0 < H) (l : ℤ) :
    lagCoeff (returnSymbol α k c H) l =
      half (aliasPhase H (quadratic (k/α)) (-(l:ℝ)/H)) c := by
  have hp : (H:ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  unfold lagCoeff half
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioc (0:ℝ) 1)
    measurableSet_Ioi (fun _ h => h.1) (by
      intro v hv
      rw [D.supp v (fun m => hv.2 ⟨hv.1,m.2.trans D.hi.le⟩),zero_mul])]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro v _
  dsimp only
  rw [D.phase,mul_assoc,← osc_mul,aliasPhase]
  congr 2
  field_simp
  ring

theorem gap :
    ∃ δ : ℝ, 0 < δ ∧ ∀ H : ℕ, 0 < H → ∀ l : ℤ, ¬keepLag H k l →
    ∀ x ∈ Icc a b,
      δ*(1+|(l:ℝ)|/H) ≤ |(k:ℝ)/α*x-(-(l:ℝ)/H)| := by
  let β := (k:ℝ)/α
  have g : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ x ∈ Icc a b,
      0 ≤ β*x ∧ β*x ≤ 1-d ∧ (k ≠ 0 → d ≤ β*x) := by
    by_cases hz : k = 0
    · exact ⟨1,one_pos,le_rfl,fun x _ => by simp [β,hz]⟩
    have hβ : 0 < β := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hz) D.pos
    have m : β*b < 1 := by
      rw [show β*b = (k:ℝ)*b/α by unfold β; ring]
      exact (div_lt_one D.pos).mpr (D.active hz).2
    let d := min 1 (min (β*a) (1-β*b))
    have hd : 0 < d := by have := D.lo; unfold d; positivity
    refine ⟨d,hd,min_le_left _ _,?_⟩
    intro x hx
    have l : d ≤ β*x := ((min_le_right _ _).trans (min_le_left _ _)).trans
      (mul_le_mul_of_nonneg_left hx.1 hβ.le)
    have u : d ≤ 1-β*b := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨hd.le.trans l,by linarith [mul_le_mul_of_nonneg_left hx.2 hβ.le],fun _ => l⟩
  obtain ⟨d,hd,hd',bd⟩ := g
  refine ⟨d/2,by positivity,?_⟩
  intro M hm l miss x hx
  have hm' : (0:ℝ) < M := by exact_mod_cast hm
  obtain ⟨lo,hi,kp⟩ := bd x hx
  rw [neg_div,sub_neg_eq_add,show |(l:ℝ)|/M = |(l:ℝ)/M| by rw [abs_div,abs_of_pos hm']]
  change d / 2 * (1+|(l:ℝ)/M|) ≤ |β*x+(l:ℝ)/M|
  unfold keepLag at miss
  rcases lt_or_ge l (-(M:ℤ)) with h | h
  · have r : (l:ℝ)/M < -1 := (div_lt_iff₀ hm').mpr (by
      rw [neg_one_mul]; exact_mod_cast h)
    rw [abs_of_neg (by linarith : (l:ℝ)/M < 0)]
    apply le_trans _ (neg_le_abs _)
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2-d) (by linarith : 0 ≤ -((l:ℝ)/M)-1)]
  have r := le_of_not_gt (fun e => miss ⟨h,e⟩)
  apply le_trans _ (le_abs_self _)
  by_cases hz : k = 0
  · rw [if_pos hz] at r
    have l' : (1:ℝ) ≤ (l:ℝ)/M := (one_le_div hm').mpr (by exact_mod_cast r)
    rw [abs_of_nonneg (by linarith : 0 ≤ (l:ℝ)/M)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2-d) (by linarith : 0 ≤ (l:ℝ)/M-1)]
  rw [if_neg hz] at r
  have l' : 0 ≤ (l:ℝ)/M := div_nonneg (by exact_mod_cast r) hm'.le
  rw [abs_of_nonneg l']
  nlinarith [kp hz,mul_nonneg (by linarith : 0 ≤ 2-d) l']

/-- Every boundary coefficient vanishes. Retaining the frequency weight
makes the estimate summable even before compressing to the finite cut. -/
theorem omitted_bound (L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 0 < H → ∀ l : ℤ, ¬ keepLag H k l →
      ‖lagCoeff (returnSymbol α k c H) l‖ ≤ C / ((H:ℝ)+|(l:ℝ)|)^L := by
  obtain ⟨δ,hd,g⟩ := D.gap
  let β := (k:ℝ)/α
  let p := fun x => β*x
  have hp := linear_smooth β
  obtain ⟨C,hc,bd⟩ := compact_mass hp (Term.coeff c D.smooth) L
    (isCompact_Icc (a := a) (b := b)) hd
  refine ⟨C,hc,?_⟩
  intro M hm l miss
  have mh : 0 < (M:ℝ) := by exact_mod_cast hm
  let w := -(l:ℝ)/M
  let T := 1+|(l:ℝ)|/M
  have ht : 1 ≤ T := le_add_of_nonneg_right (by positivity)
  have ne (x : ℝ) (hx : x ∈ Icc a b) : p x ≠ w :=
    sub_ne_zero.mp (abs_pos.mp ((mul_pos hd (zero_lt_one.trans_le ht)).trans_le (g M hm l miss x hx)))
  have cut (x : ℝ) (hx : b < x) : c x = 0 := D.supp x fun h => hx.not_ge h.2
  have guard (x : ℝ) (_ : x ∈ Icc 0 b) : p x ≠ w ∨ c =ᶠ[𝓝 x] 0 := by
    by_cases h : x ∈ Icc a b
    · exact Or.inl (ne x h)
    exact Or.inr (D.off h)
  have chain := tap_chain_away hp D.smooth (quadratic_deriv β)
    (by simp [quadratic]) cut guard M L
  have zero (n : ℕ) : divideSpeed p w (amp p w c n) 0 = 0 := by
    have h := D.off (x := 0) (fun hx => D.lo.not_ge hx.1)
    simp [divideSpeed,(amp_zero h p w n).eq_of_nhds]
  have mass : (∫ x in Ioi (0:ℝ), ‖amp p w c L x‖) ≤ C/T^L := by
    apply bd w T ht _ (chain.integrable _ le_rfl)
    intro x _ nz
    have hx : x ∈ Icc a b := by
      by_contra h
      exact nz (amp_zero (D.off h) p w L).eq_of_nhds
    exact ⟨hx,g M hm l miss x hx,amp_stages hp D.smooth L (ne x hx)⟩
  rw [D.coefficient hm]
  change ‖half (aliasPhase M (quadratic β) w) (amp p w c 0)‖ ≤ _
  rw [chain.expand mh]
  unfold p at zero
  simp only [zero,zero_div,Finset.sum_const_zero,neg_zero,zero_add,norm_div,norm_pow,
    Complex.norm_of_nonneg mh.le]
  refine (div_le_div_of_nonneg_right
    ((half_norm (chain.integrable _ le_rfl)).trans mass) (by positivity : 0 ≤ (M:ℝ)^L)).trans_eq ?_
  rw [div_div,← mul_pow]
  simp [T,add_mul,div_mul_cancel₀ _ mh.ne']

def discarded (α : ℝ) (k : ℕ) (c : ℝ → ℂ) (H : ℕ) (l : ℤ) : ℂ :=
  if keepLag H k l then 0 else lagCoeff (returnSymbol α k c H) l

theorem absolute_tail {P : ℕ} (hP : 0 < P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 0 < H →
      Summable (fun l => ‖discarded α k c H l‖) ∧
      ∑' l, ‖discarded α k c H l‖ ≤ C/(H:ℝ)^P := by
  obtain ⟨C,hc,bd⟩ := D.omitted_bound (P+1)
  refine ⟨4*C,by positivity,?_⟩
  intro M hm
  apply lattice_bound (by exact_mod_cast Nat.succ_le_of_lt hm) hc hP _ (fun _ => norm_nonneg _)
  intro l
  unfold discarded
  split
  · rw [norm_zero]; positivity
  · exact bd M hm l ‹_›

end ReturnBand

end Expansion
end Chirp
#print axioms Chirp.Expansion.ReturnBand.coefficient
#print axioms Chirp.Expansion.ReturnBand.gap
#print axioms Chirp.Expansion.ReturnBand.omitted_bound
#print axioms Chirp.Expansion.ReturnBand.absolute_tail
