import ChirpSaddle

open scoped ContDiff
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Expansion

variable {α r s t : ℝ} {H : ℕ}

/-- U_H on the representative frequency interval. The inactive piece is
a translation, even though it multiplies a zero forward coefficient. -/
def sweepUnit (α H v : ℝ) :=
  if v < α then SaddleBand.carrier α H v else oscillation (-2*Real.pi*H*v)

lemma sweepUnit_norm (α H v : ℝ) : ‖sweepUnit α H v‖ = 1 := by
  unfold sweepUnit
  split <;> exact osc_norm _

/-- Global control, also on the frequencies discarded by the guards. -/
theorem chirp_global (ha : 0 < α) (hr : α < r) (hH : 0 < H) (v : ℝ) :
    ‖chirpSymbol (taper ha hr) α H v‖ ≤ (extraRadius α r+1)*Real.sqrt H := by
  let R := extraRadius α r
  let M := ⌊R*H⌋₊+1
  have pos : (0:ℝ) < H := by exact_mod_cast hH
  have hw := Real.sqrt_pos.mpr pos
  have hR : 0 ≤ R := zero_le_one.trans (radius_gt ha hr).le
  have hM : R*H < (M:ℝ) := by simpa only [M,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (R*H)
  have m : (M:ℝ) ≤ (R+1)*H := by
    have hh : (1:ℝ) ≤ H := by exact_mod_cast Nat.succ_le_of_lt hH
    simp only [M,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (mul_nonneg hR pos.le)]
  have one : ∀ x ∈ Icc (0:ℝ) 1, taper ha hr x = 1 := fun x hx =>
    taper_one ha hr (by rw [abs_of_nonneg hx.1]; exact hx.2)
  rw [chirp_finite ha hr hH hM]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range M, 1/Real.sqrt H := by
      apply Finset.sum_le_sum
      intro n _
      rw [chirp_sample one,norm_mul,norm_pow,tone,osc_norm,one_pow,mul_one,
        norm_div,Complex.norm_of_nonneg hw.le,sample,norm_mul,osc_norm,mul_one,
        taper,Complex.norm_of_nonneg (taperBump ha hr).nonneg]
      exact div_le_div_of_nonneg_right (taperBump ha hr).le_one hw.le
    _ = (M:ℝ)/Real.sqrt H := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      rw [div_le_iff₀ hw,mul_assoc,← sq,Real.sq_sqrt pos.le]
      exact m

/-- A bounded return multiplier preserves the global order. -/
theorem corrected_global (ha : 0 < α) (hr : α < r) (hH : 0 < H)
    (j k : ℕ) (v : ℝ) {c : ℂ} {D : ℝ} (hc : ‖c‖ ≤ D) :
    ‖chirpSymbol (taper ha hr) α H v +
      ((1/Real.sqrt H : ℝ):ℂ)^j*c*sweepUnit α H v ^ (-(k:ℤ))‖ ≤
      (extraRadius α r+1+D)*Real.sqrt H := by
  have h : (1:ℝ) ≤ Real.sqrt H := Real.one_le_sqrt.mpr
    (by exact_mod_cast Nat.succ_le_of_lt hH)
  have hp := zero_lt_one.trans_le h
  rw [add_mul]
  refine (norm_add_le _ _).trans (add_le_add (chirp_global ha hr hH v) ?_)
  rw [norm_mul,norm_mul,norm_zpow,sweepUnit_norm,one_zpow,mul_one,norm_pow,
    Complex.norm_of_nonneg (by positivity : 0 ≤ 1/Real.sqrt H)]
  calc
    _ ≤ 1*D := mul_le_mul (pow_le_one₀ (by positivity) ((div_le_one hp).mpr h))
      hc (norm_nonneg _) zero_le_one
    _ ≤ _ := by rw [one_mul]; exact le_mul_of_one_le_right ((norm_nonneg c).trans hc) h

def bandGain (α : ℝ) (g : ℂ) (v : ℝ) := if v < α then g else 0

def leadingGain (α : ℝ) := bandGain α (phaseQuarter / Real.sqrt α)

lemma bandGain_local {v : ℝ} (ne : v ≠ α) (g : ℂ) :
    bandGain α g =ᶠ[𝓝 v] fun _ => bandGain α g v := by
  rcases lt_or_gt_of_ne ne with h | h
  · filter_upwards [gt_mem_nhds h] with w hw
    simp [bandGain,h,show w < α from hw]
  · filter_upwards [lt_mem_nhds h] with w hw
    simp [bandGain,h.not_gt,(show α < w from hw).not_gt]

lemma bandGain_smooth {v : ℝ} (ne : v ≠ α) (g : ℂ) :
    ContDiffAt ℝ ∞ (bandGain α g) v :=
  contDiffAt_const.congr_of_eventuallyEq (bandGain_local ne g)

theorem bandGain_rate (B : SaddleBand α s t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 0 < H → ∀ v : ℝ, v ≠ α → ∀ k : ℕ,
      ‖iteratedDeriv k (bandGain α (B.gain H) - leadingGain α) v‖ ≤ C/H := by
  obtain ⟨C,hc,b⟩ := B.gain_rate
  refine ⟨C,hc,?_⟩
  intro H hH v hv k
  have e := (bandGain_local hv (B.gain H)).sub (bandGain_local hv (phaseQuarter / Real.sqrt α))
  unfold leadingGain
  rw [e.iteratedDeriv_eq k]
  change ‖iteratedDeriv k (fun _ : ℝ =>
    bandGain α (B.gain H) v - bandGain α (phaseQuarter / Real.sqrt α) v) v‖ ≤ _
  rw [iteratedDeriv_const]
  by_cases h : k = 0 ∧ v < α
  · simpa [bandGain,h.1,h.2] using b H hH
  push Not at h
  by_cases hn : k = 0
  · simp [hn,bandGain,not_lt.mpr (h hn)]; positivity
  simp [hn]; positivity

theorem bandGain_bound (B : SaddleBand α s t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 1 ≤ H → ∀ v : ℝ, v ≠ α → ∀ k : ℕ,
      ‖iteratedDeriv k (bandGain α (B.gain H)) v‖ ≤ C := by
  obtain ⟨C,hc,b⟩ := B.gain_rate
  refine ⟨C+‖phaseQuarter / (Real.sqrt α:ℂ)‖,by positivity,?_⟩
  intro H hH v hv k
  rw [(bandGain_local hv (B.gain H)).iteratedDeriv_eq k,iteratedDeriv_const]
  have e := (b H (zero_lt_one.trans_le hH)).trans (div_le_self hc hH)
  have g := (norm_le_norm_sub_add (B.gain H) (phaseQuarter / Real.sqrt α)).trans
    (add_le_add_left e ‖phaseQuarter / (Real.sqrt α:ℂ)‖)
  unfold bandGain
  split_ifs <;> first | exact g | rw [norm_zero]; positivity

attribute [local fun_prop] ofReal_smooth

def endpointLead (v : ℝ) := 1/(1-tone v)

lemma endpointLead_smooth {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    ContDiffAt ℝ ∞ endpointLead v := by
  have e : (1:ℂ) - tone v ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm (tone_ne_one (off_seam hv.1 hv.2)))
  have h : ContDiffAt ℝ ∞ (fun w => 1 - tone w) v := by unfold tone oscillation; fun_prop
  unfold endpointLead
  simp only [one_div]
  exact h.inv e

/-- Bound the derivatives themselves, in addition to the error relative to εD. -/
theorem chirpEndpoint_bound (α : ℝ) (hs : 0 < s) (ht : t < 1) (N k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 1 ≤ H → ∀ v ∈ Icc s t,
      ‖iteratedDeriv k (chirpEndpoint α H N) v‖ ≤ C / Real.sqrt H := by
  have sub : Icc s t ⊆ Ioo (0:ℝ) 1 := Icc_subset_Ioo hs ht
  have smooth : ContDiffOn ℝ ∞ endpointLead (Ioo 0 1) :=
    fun _ hv => (endpointLead_smooth hv).contDiffWithinAt
  have c : ContinuousOn (iteratedDeriv k endpointLead) (Ioo 0 1) :=
    ((contDiffOn_infty.mp smooth k).continuousOn_iteratedDerivWithin le_rfl isOpen_Ioo.uniqueDiffOn).congr
      (iteratedDerivWithin_of_isOpen isOpen_Ioo).symm
  obtain ⟨D,bd⟩ := isCompact_Icc.exists_bound_of_continuousOn (c.mono sub)
  obtain ⟨C,hc,b⟩ := chirpEndpoint_rate α hs ht N k
  refine ⟨C + max D 0,by positivity,?_⟩
  intro H hh v hv
  have hp := zero_lt_one.trans_le hh
  have hq := Real.sqrt_pos.mpr hp
  have h := sub hv
  let F := fun w => endpointLead w / Real.sqrt H
  have a : ContDiffAt ℝ k (chirpEndpoint α H N) v :=
    contDiffAt_infty.mp (chirpEndpoint_smooth α hp h.1 h.2 N) k
  have f : ContDiffAt ℝ k F v :=
    (contDiffAt_infty.mp (endpointLead_smooth h) k).div_const (Real.sqrt H:ℂ)
  have e : ‖iteratedDeriv k (chirpEndpoint α H N - F) v‖ ≤ C * Real.sqrt H / H^2 :=
    b H hh v hv
  rw [iteratedDeriv_sub a f] at e
  rw [add_div]
  apply (norm_le_norm_sub_add _ (iteratedDeriv k F v)).trans
  apply add_le_add (e.trans _) _
  · rw [div_le_div_iff₀ (by positivity) hq,mul_assoc,← sq,Real.sq_sqrt hp.le]
    exact mul_le_mul_of_nonneg_left (by nlinarith : H ≤ H^2) hc
  · unfold F
    rw [iteratedDeriv_div_const,norm_div,Complex.norm_of_nonneg hq.le]
    exact div_le_div_of_nonneg_right ((bd v hv).trans (le_max_left _ _)) hq.le

end Expansion
end Chirp
#print axioms Chirp.Expansion.sweepUnit_norm
#print axioms Chirp.Expansion.chirp_global
#print axioms Chirp.Expansion.corrected_global
#print axioms Chirp.Expansion.bandGain_rate
#print axioms Chirp.Expansion.bandGain_bound
#print axioms Chirp.Expansion.chirpEndpoint_bound
