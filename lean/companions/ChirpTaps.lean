import Inactive
import Sampled
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open scoped ContDiff
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Expansion

open Term

/-- Section 1, with the direct term omitted since its lag never occurs in the cut. -/
def chirpTap (α : ℝ) (H k : ℕ) : ℂ :=
  if 0 < k ∧ k ≤ H then oscillation (Real.pi*α*k^2/H) / Real.sqrt H else 0

/-- The scalar and lag modulation from Section 2. -/
def modulation (α : ℝ) (H k : ℕ) := oscillation (Real.pi*α*H) * tone α ^ k

theorem modulation_unit (α : ℝ) (H k : ℕ) : ‖modulation α H k‖ = 1 := by
  simp [modulation,tone,osc_norm]

def quadratic (α x : ℝ) := α*x^2/2

/-- Negative auxiliary lags vanish. For 0 ≤ n < H, use the actual tap
at physical lag H-n. Only the unused coefficients n ≥ H use the taper. -/
def chirpCoefficient (χ : ℝ → ℂ) (α : ℝ) (H : ℕ) (n : ℤ) : ℂ :=
  if n < 0 then 0 else
  if n < (H:ℤ) then modulation α H (H-n.toNat) * chirpTap α H (H-n.toNat)
  else sample χ (quadratic α) H 0 n.toNat / Real.sqrt H

def chirpSymbol (χ : ℝ → ℂ) (α : ℝ) (H : ℕ) (v : ℝ) : ℂ :=
  ∑' n : ℕ, chirpCoefficient χ α H n * tone v ^ n

/-- Entrywise compression, including zero padding. The taper can be arbitrary. -/
theorem chirp_cut_entry (χ : ℝ → ℂ) (α : ℝ) {H : ℕ} (i s : Fin (2*H)) :
    chirpCoefficient χ α H ((i.val:ℤ)-H-s.val) =
      modulation α H (i.rev.val+s.val+1) * chirpTap α H (i.rev.val+s.val+1) := by
  have h := lag_index i s
  let n : ℤ := (i.val:ℤ)-H-s.val
  change chirpCoefficient χ α H n = _
  have l : (↑(i.rev.val+s.val+1 : ℕ) : ℤ) = (H:ℤ)-n := h
  unfold chirpCoefficient
  split_ifs with neg lt
  · have e : H < i.rev.val+s.val+1 := by omega
    rw [chirpTap,if_neg (fun m => e.not_ge m.2),mul_zero]
  · rw [show H-n.toNat = i.rev.val+s.val+1 by omega]
  · omega

/-- The reversed cut of the original taps, undoing the unit modulation. -/
theorem chirp_cut (χ : ℝ → ℂ) (α : ℝ) (H : ℕ) :
    sampled H (chirpTap α H) = Matrix.toEuclideanLin (Matrix.of fun i s : Fin (2*H) =>
      (modulation α H (i.rev.val+s.val+1))⁻¹ *
      chirpCoefficient χ α H ((i.val:ℤ)-H-s.val)) := by
  unfold sampled
  congr 1
  ext i s
  have h : modulation α H (i.rev.val+s.val+1) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [modulation_unit]; exact one_ne_zero)
  simp only [Matrix.of_apply,chirp_cut_entry,inv_mul_cancel_left₀ h]

lemma tone_pow (v : ℝ) (n : ℕ) : tone v ^ n = oscillation (-2*Real.pi*v*n) := by
  unfold tone oscillation
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma modulation_tap (α : ℝ) {H n : ℕ} (hn : n < H) :
    modulation α H (H-n) * chirpTap α H (H-n) =
      oscillation (2*Real.pi*(H*quadratic α (n/H))) / Real.sqrt H := by
  have hH : (H:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hn).ne'
  rw [modulation,chirpTap,if_pos ⟨Nat.sub_pos_of_lt hn,Nat.sub_le _ _⟩,
    tone_pow,← mul_div_assoc,← osc_mul,← osc_mul,Nat.cast_sub hn.le]
  congr 2
  unfold quadratic
  field_simp
  ring

lemma chirp_sample {χ : ℝ → ℂ} (one : ∀ x ∈ Icc (0:ℝ) 1, χ x = 1)
    (α : ℝ) (H n : ℕ) :
    chirpCoefficient χ α H n = sample χ (quadratic α) H 0 n / Real.sqrt H := by
  rw [chirpCoefficient,if_neg (not_lt.mpr (Int.natCast_nonneg n)),Int.toNat_natCast]
  simp only [Int.ofNat_lt]
  split_ifs with hn
  · have hH : (0:ℝ) < H := by exact_mod_cast Nat.zero_lt_of_lt hn
    have m : (n:ℝ)/H ∈ Icc (0:ℝ) 1 :=
      ⟨by positivity,(div_le_one hH).mpr (by exact_mod_cast hn.le)⟩
    simp only [modulation_tap α hn,sample,one _ m,one_mul,mul_zero,sub_zero]
  rfl

theorem chirp_lift {χ : ℝ → ℂ} (one : ∀ x ∈ Icc (0:ℝ) 1, χ x = 1)
    (α : ℝ) (H : ℕ) (v : ℝ) :
    chirpSymbol χ α H v = tapSymbol χ (quadratic α) H v := by
  rw [chirpSymbol,tapSymbol,← tsum_div_const]
  apply tsum_congr
  intro n
  rw [chirp_sample one,tone_pow,div_mul_eq_mul_div]
  simp only [sample,mul_zero,sub_zero,mul_assoc,← osc_mul]
  congr 3
  ring

variable {α s t : ℝ}

/-- The extension ends halfway between 1 and s/α. -/
def extraRadius (α s : ℝ) := (α+s)/(2*α)

lemma radius_gt (ha : 0 < α) (hs : α < s) : 1 < extraRadius α s := by
  rw [extraRadius,one_lt_div (by positivity)]
  linarith

lemma radius_lt (ha : 0 < α) (hs : α < s) : α * extraRadius α s < s := by
  unfold extraRadius
  field_simp
  linarith

def taperBump (ha : 0 < α) (hs : α < s) : ContDiffBump (0:ℝ) :=
  ⟨1, extraRadius α s, one_pos, radius_gt ha hs⟩

def taper (ha : 0 < α) (hs : α < s) (x : ℝ) : ℂ := taperBump ha hs x

lemma taper_smooth (ha : 0 < α) (hs : α < s) : ContDiff ℝ ∞ (taper ha hs) :=
  Complex.ofRealCLM.contDiff.comp (taperBump ha hs).contDiff

lemma taper_one (ha : 0 < α) (hs : α < s) {x : ℝ} (hx : |x| ≤ 1) :
    taper ha hs x = 1 := by
  rw [taper,(taperBump ha hs).one_of_mem_closedBall,Complex.ofReal_one]
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]
  exact hx

lemma taper_zero (ha : 0 < α) (hs : α < s) (x : ℝ) (hx : extraRadius α s < x) :
    taper ha hs x = 0 := by
  rw [taper,(taperBump ha hs).zero_of_le_dist,Complex.ofReal_zero]
  rw [Real.dist_eq,sub_zero]
  exact hx.le.trans (le_abs_self x)

theorem chirp_support (ha : 0 < α) (hs : α < s) {H : ℕ} (hH : 0 < H)
    (n : ℕ) (hn : extraRadius α s * H < n) :
    chirpCoefficient (taper ha hs) α H n = 0 := by
  have h : (0:ℝ) < H := by exact_mod_cast hH
  rw [chirp_sample (fun _ hx => taper_one ha hs (by rw [abs_of_nonneg hx.1]; exact hx.2))]
  simp only [sample,taper_zero ha hs _ ((lt_div_iff₀ h).mpr hn),zero_mul,zero_div]

/-- The Fourier series in the conclusion is literally a finite sum.
The bound M need only exceed the last possible auxiliary index. -/
theorem chirp_finite (ha : 0 < α) (hs : α < s) {H M : ℕ} (hH : 0 < H)
    (hM : extraRadius α s * H < M) (v : ℝ) :
    chirpSymbol (taper ha hs) α H v =
      ∑ n ∈ Finset.range M, chirpCoefficient (taper ha hs) α H n * tone v ^ n := by
  apply tsum_eq_sum
  intro n hn
  have h : (M:ℝ) ≤ n := by exact_mod_cast (not_lt.mp (mt Finset.mem_range.mpr hn))
  rw [chirp_support ha hs hH n (hM.trans_le h),zero_mul]

lemma linear_smooth (α : ℝ) : ContDiff ℝ ∞ (fun x : ℝ => α*x) := by fun_prop

lemma quadratic_deriv (α x : ℝ) : HasDerivAt (quadratic α) (α*x) x := by
  apply (((hasDerivAt_id' x).pow 2).const_mul α).div_const 2 |>.congr_deriv
  ring

def chirpEndpoint (α : ℝ) (H : ℝ) (N : ℕ) :=
  tapEndpoint (linear_smooth α) (contDiff_const (c := (1:ℂ))) H N

/-- The frequency interval may be widened without changing the taps or taper. -/
theorem inactive_chirp_on (ha : 0 < α) (hs : α < s) {u : ℝ}
    (hu : α * extraRadius α s < u) (ht : t < 1) {N : ℕ} (hn : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 0 < H → ∀ v ∈ Icc u t,
      ‖chirpSymbol (taper ha hs) α H v - chirpEndpoint α H N v‖ ≤
        C*Real.sqrt H/(H:ℝ)^(N+1) := by
  have rb : 0 ≤ extraRadius α s := zero_le_one.trans (radius_gt ha hs).le
  have rg (x : ℝ) (hx : x ∈ Icc 0 (extraRadius α s)) :
      α*x ∈ Icc 0 (α*extraRadius α s) :=
    ⟨mul_nonneg ha.le hx.1,mul_le_mul_of_nonneg_left hx.2 ha.le⟩
  obtain ⟨C,hc,bd⟩ := inactive_expansion (linear_smooth α) (taper_smooth ha hs)
    (quadratic_deriv α) (by simp [quadratic]) (mul_zero _) rb (taper_zero ha hs)
    rg hu ht hn
  have e : taper ha hs =ᶠ[𝓝 0] fun _ => (1:ℂ) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) zero_lt_one] with x hx
    exact taper_one ha hs (abs_le.mpr ⟨hx.1.le,hx.2.le⟩)
  refine ⟨C,hc,?_⟩
  intro H hH v hv
  have hm : ∀ x ∈ Icc (0:ℝ) 1, taper ha hs x = 1 := fun x hx =>
    taper_one ha hs (by rw [abs_of_nonneg hx.1]; exact hx.2)
  rw [chirp_lift hm,chirpEndpoint,← tapEndpoint_congr (linear_smooth α) (taper_smooth ha hs)
    contDiff_const (mul_zero _) e H N ((lt_of_le_of_lt (mul_nonneg ha.le rb) hu).trans_le hv.1) (hv.2.trans_lt ht)]
  exact bd H (by exact_mod_cast hH) v hv

/-- A.2 for the modulated, reversed original taps. The same explicit
taper works for every horizon and every truncation order. -/
theorem inactive_chirp (ha : 0 < α) (hs : α < s) (ht : t < 1)
    {N : ℕ} (hn : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 0 < H → ∀ v ∈ Icc s t,
      ‖chirpSymbol (taper ha hs) α H v - chirpEndpoint α H N v‖ ≤
        C*Real.sqrt H/(H:ℝ)^(N+1) :=
  inactive_chirp_on ha hs (radius_lt ha hs) ht hn

/-- The paper takes L = j+2 integrations, with ε = 1/√H. The same
estimate holds on an open neighborhood of the entire retained interval. -/
theorem inactive_A2 (ha : 0 < α) (hs : α < s) (ht : t < 1) (j : ℕ) :
    ∃ U : Set ℝ, IsOpen U ∧ Icc s t ⊆ U ∧ U ⊆ Ioo α 1 ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 0 < H → ∀ v ∈ U,
      ‖chirpSymbol (taper ha hs) α H v - chirpEndpoint α H (j+1) v‖ ≤
        C*(1/Real.sqrt H)^(j+1) := by
  obtain ⟨u,hu,us⟩ := exists_between (radius_lt ha hs)
  obtain ⟨w,tw,hw⟩ := exists_between ht
  have au : α < u := (lt_mul_of_one_lt_right ha (radius_gt ha hs)).trans hu
  obtain ⟨C,hc,bd⟩ := inactive_chirp_on ha hs hu hw (Nat.succ_pos j)
  refine ⟨Ioo u w,isOpen_Ioo,Icc_subset_Ioo us tw,Ioo_subset_Ioo au.le hw.le,C,hc,?_⟩
  intro H hH v hv
  have h : (1:ℝ) ≤ H := by exact_mod_cast Nat.succ_le_of_lt hH
  have hp := zero_lt_one.trans_le h
  have hq := Real.sqrt_pos.mpr hp
  have le : Real.sqrt H ≤ (H:ℝ) := by nlinarith [Real.sq_sqrt hp.le]
  apply (bd H hH v ⟨hv.1.le,hv.2.le⟩).trans
  calc
    _ ≤ C*H/(H:ℝ)^(j+1+1) := by gcongr
    _ = C*(1/(H:ℝ))^(j+1) := by rw [div_pow,one_pow,pow_succ _ (j+1)]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (one_div_le_one_div_of_le hq le) _) hc

/-- The retained factor is smooth on the seam-free frequency interval. -/
theorem chirpEndpoint_smooth (α : ℝ) {H v : ℝ} (hh : 0 < H) (hv : 0 < v)
    (hv' : v < 1) (N : ℕ) : ContDiffAt ℝ ∞ (chirpEndpoint α H N) v :=
  tapEndpoint_smooth (linear_smooth α) contDiff_const (mul_zero _) hh hv hv' N

/-- Derivative control applies to the retained factor d_H after subtracting εD. -/
theorem chirpEndpoint_rate (α : ℝ) (hs : 0 < s) (ht : t < 1) (N k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 1 ≤ H → ∀ v ∈ Icc s t,
      ‖iteratedDeriv k (fun w => chirpEndpoint α H N w -
        (1 / (1-tone w)) / Real.sqrt H) v‖ ≤ C*Real.sqrt H/H^2 := by
  simpa only [chirpEndpoint,refTerm,Complex.ofReal_one,one_mul] using
    tapEndpoint_rate (linear_smooth α) (contDiff_const (c := (1:ℂ))) (mul_zero _) hs ht N k

/-- In particular, the extended multiplier itself is εD + O(ε³) uniformly. -/
theorem inactive_leading (ha : 0 < α) (hs : α < s) (ht : t < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 0 < H → ∀ v ∈ Icc s t,
      ‖chirpSymbol (taper ha hs) α H v - (1 / (1-tone v)) / Real.sqrt H‖ ≤
        C*Real.sqrt H/(H:ℝ)^2 := by
  obtain ⟨A,ha',a⟩ := inactive_chirp ha hs ht (N := 1) one_pos
  obtain ⟨B,hb,b⟩ := chirpEndpoint_rate α (ha.trans hs) ht 1 0
  refine ⟨A+B,by positivity,?_⟩
  intro H hH v hv
  have h := b H (by exact_mod_cast Nat.succ_le_of_lt hH) v hv
  rw [iteratedDeriv_zero] at h
  rw [add_mul,add_div]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (chirpEndpoint α H 1 v) _).trans
    (add_le_add (a H hH v hv) h)

end Expansion
end Chirp
#print axioms Chirp.Expansion.modulation_unit
#print axioms Chirp.Expansion.chirp_cut_entry
#print axioms Chirp.Expansion.chirp_cut
#print axioms Chirp.Expansion.chirp_lift
#print axioms Chirp.Expansion.chirp_support
#print axioms Chirp.Expansion.chirp_finite
#print axioms Chirp.Expansion.inactive_chirp_on
#print axioms Chirp.Expansion.inactive_chirp
#print axioms Chirp.Expansion.inactive_A2
#print axioms Chirp.Expansion.chirpEndpoint_smooth
#print axioms Chirp.Expansion.chirpEndpoint_rate
#print axioms Chirp.Expansion.inactive_leading
