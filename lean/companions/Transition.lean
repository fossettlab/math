import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter Topology Set
noncomputable section
namespace Chirp

-- n indexes the transition j = n+1.
def tail (a : ℝ) (n : ℕ) (v : ℝ) :=
  min (min (v/a) 1) (max (1 - n * min (v/a) 1) 0)

def layer (a : ℝ) (n : ℕ) (v : ℝ) := tail a n v - tail a (n+1) v
def plateau (a : ℝ) (n : ℕ) := 1 - ∫ v in Ioo (0:ℝ) 1, tail a n v
def peak (a : ℝ) (n : ℕ) := a ^ ((n:ℝ)/2)
def wave (n : ℕ) (v : ℝ) := (2 * Real.sin (Real.pi * v))^(n+1)
def curve (a : ℝ) (n : ℕ) (b : ℝ) :=
  plateau a n + ∫ v in Ioo (0:ℝ) 1, if b * wave n v < peak a n then layer a n v else 0

lemma wave_pos (n : ℕ) {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) : 0 < wave n v := by
  have h := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hv.1)
    (mul_lt_of_lt_one_right Real.pi_pos hv.2)
  unfold wave
  positivity

lemma rising (n : ℕ) : StrictMonoOn (wave n) (Icc 0 (1/2)) := by
  intro x hx y hy hxy
  have mem : ∀ t : ℝ, t ∈ Icc (0:ℝ) (1/2) →
      Real.pi*t ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by
    intro t ht
    constructor <;> nlinarith [Real.pi_pos, ht.1, ht.2]
  have h := Real.strictMonoOn_sin (mem x hx) (mem y hy) (mul_lt_mul_of_pos_left hxy Real.pi_pos)
  have nn := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.1)
    (show Real.pi*x ≤ Real.pi by nlinarith [Real.pi_pos, hx.2])
  exact pow_lt_pow_left₀ (by linarith : 2 * Real.sin (Real.pi*x) < 2 * Real.sin (Real.pi*y))
    (by positivity) (by omega)

theorem no_ties (a : ℝ) (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ v ∂volume.restrict (Ioo (0:ℝ) 1), b * wave n v ≠ peak a n := by
  let S := {v : ℝ | v ∈ Icc (0:ℝ) (1/2) ∧ b * wave n v = peak a n}
  have hS : S.Subsingleton := by
    intro x hx y hy
    exact (rising n).injOn hx.1 hy.1 (mul_left_cancel₀ hb.ne' (hx.2.trans hy.2.symm))
  have h := (hS.countable.union (hS.countable.image (fun x => 1-x))).measure_zero volume
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [show ∀ᵐ v ∂volume, v ∉ S ∪ (fun x => 1-x) '' S from by
    rw [ae_iff]; simpa only [not_not, setOf_mem_eq] using h] with v hv hmem he
  apply hv
  rcases le_total v (1/2) with hle | hge
  · exact Or.inl ⟨⟨hmem.1.le,hle⟩,he⟩
  · right
    refine ⟨1-v, ⟨⟨by linarith [hmem.2],by linarith⟩,?_⟩,by ring⟩
    simpa only [wave, mul_sub, mul_one, Real.sin_pi_sub] using he

lemma tail_int (a : ℝ) (n : ℕ) : IntegrableOn (tail a n) (Ioo 0 1) := by
  have c : Continuous (tail a n) := by unfold tail; fun_prop
  exact (c.integrableOn_Icc).mono_set Ioo_subset_Icc_self

lemma layer_int (a : ℝ) (n : ℕ) : IntegrableOn (layer a n) (Ioo 0 1) :=
  (tail_int a n).sub (tail_int a (n+1))

theorem total_jump (a : ℝ) (n : ℕ) :
    plateau a n + (∫ v in Ioo (0:ℝ) 1, layer a n v) = plateau a (n+1) := by
  unfold plateau layer
  rw [integral_sub (tail_int a n) (tail_int a (n+1))]
  ring

lemma curve_limit (a : ℝ) (n : ℕ) (l : Filter ℝ) [l.IsCountablyGenerated]
    (f : ℝ → ℝ) (h : ∀ v ∈ Ioo (0:ℝ) 1, ∀ᶠ b in l,
      (if b * wave n v < peak a n then layer a n v else 0) = f v) :
    Tendsto (curve a n) l (𝓝 (plateau a n + ∫ v in Ioo (0:ℝ) 1, f v)) := by
  unfold curve
  apply tendsto_const_nhds.add
  apply tendsto_integral_filter_of_dominated_convergence (fun v => ‖layer a n v‖)
  · apply Eventually.of_forall
    intro b
    have c : Continuous (layer a n) := by unfold layer tail; fun_prop
    have w : Continuous (wave n) := by unfold wave; fun_prop
    exact (c.measurable.ite (measurableSet_lt (measurable_const.mul w.measurable)
      measurable_const) measurable_const).aestronglyMeasurable
  · exact Eventually.of_forall fun b => Eventually.of_forall fun v => by
      split <;> simp
  · exact (layer_int a n).norm
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact tendsto_const_nhds.congr' ((h v hv).mono fun _ e => e.symm)

theorem endpoints {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Tendsto (curve a n) (𝓝[>] 0) (𝓝 (plateau a (n+1))) ∧
    Tendsto (curve a n) atTop (𝓝 (plateau a n)) := by
  constructor
  · rw [← total_jump]
    apply curve_limit
    intro v hv
    have hp : 0 < peak a n := by unfold peak; positivity
    have t : Tendsto (fun b : ℝ => b * wave n v) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
        nhdsWithin_le_nhds).mul_const (wave n v)
    filter_upwards [t.eventually (gt_mem_nhds hp)] with b hb using if_pos hb
  · have h := curve_limit a n atTop (fun _ => 0) (by
      intro v hv
      filter_upwards [eventually_ge_atTop (peak a n / wave n v)] with b hb
      exact if_neg (not_lt.mpr ((div_le_iff₀ (wave_pos n hv)).mp hb)))
    simpa using h

def weakCurve (a : ℝ) (n : ℕ) (b : ℝ) :=
  plateau a n + ∫ v in Ioo (0:ℝ) 1, if b * wave n v ≤ peak a n then layer a n v else 0

theorem collapse (a : ℝ) (n : ℕ) {b : ℝ} (hb : 0 < b) :
    weakCurve a n b = curve a n b := by
  unfold weakCurve curve
  congr 1
  apply integral_congr_ae
  filter_upwards [no_ties a n hb] with v hv
  simp only [le_iff_lt_or_eq, hv, or_false]

def scale (k b : ℝ) (H : ℕ) := b * (H:ℝ)^(-k)
def half (n : ℕ) := (n:ℝ)/2

lemma compare_scales {k r b c : ℝ} (hk : k < r) (hc : 0 < c) :
    ∀ᶠ H : ℕ in atTop, scale r b H ≤ scale k c H := by
  have t := (tendsto_rpow_neg_atTop (sub_pos.mpr hk)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have u : Tendsto (fun H : ℕ => b * (H:ℝ)^(-(r-k))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using t.const_mul b
  filter_upwards [u.eventually (gt_mem_nhds hc), eventually_gt_atTop 0] with H h hH
  have pos : 0 < (H:ℝ) := by exact_mod_cast hH
  change b * (H:ℝ)^(-(r-k)) < c at h
  unfold scale
  rw [show -r = -(r-k) + -k by ring, Real.rpow_add pos, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.le (by positivity)

-- Each count is already divided by H. Bracket is the eventual form of (2).
def Bracket (a : ℝ) (lo hi : ℕ → ℝ → ℝ) :=
  ∀ n : ℕ, ∀ b : ℝ, 0 < b →
    (∀ x < curve a n b, ∀ᶠ H in atTop, x < lo H (scale (half (n+1)) b H)) ∧
    (∀ x > weakCurve a n b, ∀ᶠ H in atTop, hi H (scale (half (n+1)) b H) < x)

def Between (lo f hi : ℕ → ℝ → ℝ) :=
  ∀ H : ℕ, 0 < H → ∀ t : ℝ, 0 < t → lo H t ≤ f H t ∧ f H t ≤ hi H t

theorem critical {a : ℝ} {lo hi f : ℕ → ℝ → ℝ} (bounds : Bracket a lo hi)
    (mid : Between lo f hi) (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun H => f H (scale (half (n+1)) b H)) atTop (𝓝 (curve a n b)) := by
  obtain ⟨lower,upper⟩ := bounds n b hb
  rw [collapse a n hb] at upper
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [lower x hx, eventually_gt_atTop 0] with H h hH
    exact h.trans_le (mid H hH _ (by unfold scale; positivity)).1
  · intro x hx
    filter_upwards [upper x hx, eventually_gt_atTop 0] with H h hH
    exact lt_of_le_of_lt (mid H hH _ (by unfold scale; positivity)).2 h

def Strong (a : ℝ) (lo : ℕ → ℝ → ℝ) :=
  ∀ k b : ℝ, 0 < k → 0 < b → ∀ x < plateau a 0,
    ∀ᶠ H in atTop, x < lo H (scale k b H)

theorem between_scales {a : ℝ} (ha : 0 < a) {lo hi f : ℕ → ℝ → ℝ}
    (bounds : Bracket a lo hi) (strong : Strong a lo) (mid : Between lo f hi)
    (mono : ∀ H, AntitoneOn (f H) (Ioi 0))
    (j : ℕ) {k b : ℝ} (hb : 0 < b) (hk : half j < k) (hr : k < half (j+1)) :
    Tendsto (fun H => f H (scale k b H)) atTop (𝓝 (plateau a j)) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    cases j with
    | zero =>
      filter_upwards [strong k b (by simpa [half] using hk) hb x hx,
        eventually_gt_atTop 0] with H h hH
      exact h.trans_le (mid H hH _ (by unfold scale; positivity)).1
    | succ n =>
      obtain ⟨c,hc,hx'⟩ := ((show ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c from self_mem_nhdsWithin).and
        ((endpoints ha n).1.eventually (lt_mem_nhds hx))).exists
      have pos : 0 < c := hc
      have t := critical bounds mid n pos
      filter_upwards [t.eventually (lt_mem_nhds hx'), compare_scales (b := b) hk pos,
        eventually_gt_atTop 0] with H h hle hH
      exact lt_of_lt_of_le h (mono H (by rw [mem_Ioi]; unfold scale; positivity)
        (by rw [mem_Ioi]; unfold scale; positivity) hle)
  · intro x hx
    obtain ⟨c,hc,hx'⟩ := ((eventually_gt_atTop (0:ℝ)).and
      ((endpoints ha j).2.eventually (gt_mem_nhds hx))).exists
    have t := critical bounds mid j hc
    filter_upwards [t.eventually (gt_mem_nhds hx'), compare_scales (b := c) hr hb,
      eventually_gt_atTop 0] with H h hle hH
    exact lt_of_le_of_lt (mono H (by rw [mem_Ioi]; unfold scale; positivity)
      (by rw [mem_Ioi]; unfold scale; positivity) hle) h

def ramp (a : ℝ) (n : ℕ) (v : ℝ) := max (1 - n * (v/a)) 0

lemma tail_diff (a : ℝ) (n : ℕ) {v : ℝ} (ha : 0 < a) (hv : 0 < v) :
    tail a n v = ramp a n v - ramp a (n+1) v := by
  unfold tail ramp
  push_cast
  have hv' := div_pos hv ha
  rcases le_total (v/a) 1 with h | h
  · rw [min_eq_left h]
    grind
  · rw [min_eq_right h]
    cases n with
    | zero => norm_num; grind
    | succ n =>
      push_cast
      have h1 : 1 ≤ ((n:ℝ)+1)*(v/a) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      grind

lemma ramp_area {a : ℝ} (ha : 0 < a) (ha' : a < 1) (n : ℕ) :
    (∫ v in Ioo (0:ℝ) 1, ramp a (n+1) v) = a / (2 * (n+1:ℝ)) := by
  let u := a / ((n:ℝ)+1)
  have up : 0 < u := by unfold u; positivity
  have ul : u < 1 := (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr (by linarith)
  let f := fun v : ℝ => 1 - ((n:ℝ)+1)*(v/a)
  have eq : ramp a (n+1) = (Iio u).indicator f := by
    funext v
    unfold ramp
    push_cast
    by_cases h : v < u
    · rw [indicator_of_mem (show v ∈ Iio u from h)]
      apply max_eq_left
      have hv := (lt_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp h
      rw [← mul_div_assoc, sub_nonneg, div_le_iff₀ ha]
      linarith
    · rw [indicator_of_notMem (show v ∉ Iio u from h)]
      apply max_eq_right
      have hv := (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp (le_of_not_gt h)
      rw [← mul_div_assoc, sub_nonpos, le_div_iff₀ ha]
      linarith
  have inter : Ioo (0:ℝ) 1 ∩ Iio u = Ioo 0 u := by ext; simp; grind
  rw [eq, setIntegral_indicator measurableSet_Iio, inter, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le up.le]
  unfold f
  rw [intervalIntegral.integral_sub (by exact intervalIntegrable_const)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div, integral_id]
  simp only [smul_eq_mul]
  unfold u
  field_simp
  ring

theorem plateau_value {a : ℝ} (ha : 0 < a) (ha' : a < 1) (j : ℕ) :
    plateau a j = if j = 0 then a/2 else 1 - a / (2 * j * (j+1:ℝ)) := by
  have ri (n : ℕ) : IntegrableOn (ramp a n) (Ioo 0 1) := by
    have c : Continuous (ramp a n) := by unfold ramp; fun_prop
    exact (c.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have eq : (∫ v in Ioo (0:ℝ) 1, tail a j v) =
      ∫ v in Ioo (0:ℝ) 1, ramp a j v - ramp a (j+1) v := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro v hv
    exact tail_diff a j ha hv.1
  unfold plateau
  rw [eq, integral_sub (ri j) (ri (j+1)), ramp_area ha ha']
  cases j with
  | zero =>
    have h : ramp a 0 = fun _ => 1 := by ext; simp [ramp]
    rw [h, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const]
    norm_num
  | succ n =>
    rw [ramp_area ha ha', if_neg (Nat.succ_ne_zero _)]
    push_cast
    field_simp
    ring

end Chirp
#print axioms Chirp.no_ties
#print axioms Chirp.endpoints
#print axioms Chirp.critical
#print axioms Chirp.between_scales
#print axioms Chirp.plateau_value
