import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic

open Set MeasureTheory
noncomputable section
namespace Chirp
variable {ι : Type} {a b : ℝ} {n : ℕ} {flat : Prop} {f g : ι → ℝ → ℝ}

/-- Uniformly bounded derivatives on the band, optionally zero at both endpoints.
The family index can include the horizon and both lattice positions. -/
def Regular (a b : ℝ) (flat : Prop) : ℕ → (ι → ℝ → ℝ) → Prop
  | 0, f => (∀ i, ContinuousOn (f i) (uIcc a b)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ uIcc a b, ‖f i x‖ ≤ C) ∧
      (flat → ∀ i, f i a = 0 ∧ f i b = 0)
  | n+1, f => Regular a b flat n f ∧ ∃ d, Regular a b flat n d ∧
      ∀ i, ∀ x ∈ uIcc a b, HasDerivAt (f i) (d i x) x

lemma Regular.zero (h : Regular a b flat n f) : Regular a b flat 0 f := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.1

lemma Regular.add (h : Regular a b flat n f) (k : Regular a b flat n g) :
    Regular a b flat n (fun i x => f i x + g i x) := by
  induction n generalizing f g with
  | zero =>
    rw [Regular] at *
    obtain ⟨C,hc,bc⟩ := h.2.1
    obtain ⟨D,hd,bd⟩ := k.2.1
    refine ⟨fun i => (h.1 i).add (k.1 i),⟨C+D,add_nonneg hc hd,fun i x hx =>
      (norm_add_le _ _).trans (add_le_add (bc i x hx) (bd i x hx))⟩,?_⟩
    intro hf i
    simp [(h.2.2 hf i).1,(h.2.2 hf i).2,(k.2.2 hf i).1,(k.2.2 hf i).2]
  | succ n ih =>
    obtain ⟨d,hd,ed⟩ := h.2
    obtain ⟨e,he,ee⟩ := k.2
    exact ⟨ih h.1 k.1,_,ih hd he,fun i x hx => (ed i x hx).add (ee i x hx)⟩

lemma Regular.mul (h : Regular a b flat n f) (k : Regular a b False n g) :
    Regular a b flat n (fun i x => f i x * g i x) := by
  induction n generalizing f g with
  | zero =>
    rw [Regular] at *
    obtain ⟨C,hc,bc⟩ := h.2.1
    obtain ⟨D,hd,bd⟩ := k.2.1
    refine ⟨fun i => (h.1 i).mul (k.1 i),⟨C*D,mul_nonneg hc hd,?_⟩,?_⟩
    · intro i x hx
      rw [norm_mul]; exact mul_le_mul (bc i x hx) (bd i x hx) (norm_nonneg _) hc
    · intro hf i
      simp [(h.2.2 hf i).1,(h.2.2 hf i).2]
  | succ n ih =>
    obtain ⟨d,hd,ed⟩ := h.2
    obtain ⟨e,he,ee⟩ := k.2
    exact ⟨ih h.1 k.1,_,(ih hd k.1).add (ih h.1 he),
      fun i x hx => (ed i x hx).mul (ee i x hx)⟩

lemma regular_const (c : ℝ) : Regular a b False n (fun _ : ι => fun _ => c) := by
  induction n generalizing c with
  | zero => exact ⟨fun _ => continuousOn_const, ⟨‖c‖,norm_nonneg _,fun _ _ _ => le_rfl⟩,
      fun h => h.elim⟩
  | succ n ih => exact ⟨ih c,_,ih 0,fun _ x _ => hasDerivAt_const x c⟩

lemma Regular.inv (h : Regular a b False n f) {δ : ℝ} (hd : 0 < δ)
    (lo : ∀ i, ∀ x ∈ uIcc a b, δ ≤ ‖f i x‖) :
    Regular a b False n (fun i x => (f i x)⁻¹) := by
  have nz (i : ι) (x) (hx : x ∈ uIcc a b) : f i x ≠ 0 :=
    norm_pos_iff.mp (hd.trans_le (lo i x hx))
  induction n with
  | zero =>
    rw [Regular] at h
    refine ⟨fun i => (h.1 i).inv₀ (nz i), ⟨δ⁻¹,by positivity,?_⟩,fun h => h.elim⟩
    intro i x hx
    rw [norm_inv]; simpa only [one_div] using one_div_le_one_div_of_le hd (lo i x hx)
  | succ n ih =>
    obtain ⟨d,hd',ed⟩ := h.2
    have w := ih h.1
    refine ⟨w,_,((hd'.mul (regular_const (-1))).mul w).mul w,?_⟩
    intro i x hx
    rw [show d i x * -1 * (f i x)⁻¹ * (f i x)⁻¹ = -d i x / f i x ^ 2 by
      rw [div_eq_mul_inv, ← inv_pow]; ring]
    exact (ed i x hx).inv (nz i x hx)

def oscillation (u : ℝ) : ℂ := Complex.exp (Complex.I * (u:ℂ))

lemma osc_norm (u : ℝ) : ‖oscillation u‖ = 1 := by simp [oscillation,Complex.norm_exp]

lemma osc_deriv {φ : ℝ → ℝ} {x r : ℝ} (h : HasDerivAt φ r x) :
    HasDerivAt (fun t => oscillation (φ t))
      (oscillation (φ x) * (Complex.I * r)) x := by
  exact (h.ofReal_comp.const_mul Complex.I).cexp

def integralWave (a b : ℝ) (u φ : ℝ → ℝ) :=
  ∫ x in a..b, (u x : ℂ) * oscillation (φ x)

lemma by_parts {u q φ d : ℝ → ℝ} {R : ℝ}
    (hq : ContinuousOn q (uIcc a b)) (nz : ∀ x ∈ uIcc a b, q x ≠ 0)
    (phase : ∀ x ∈ uIcc a b, HasDerivAt φ (R * q x) x)
    (hd : ContinuousOn d (uIcc a b))
    (df : ∀ x ∈ uIcc a b, HasDerivAt (fun t => u t * (q t)⁻¹) (d x) x)
    (edge : u a * (q a)⁻¹ = 0 ∧ u b * (q b)⁻¹ = 0) :
    ‖R‖ * ‖integralWave a b u φ‖ = ‖integralWave a b d φ‖ := by
  let v := fun x => oscillation (φ x)
  let w := fun x => ((u x * (q x)⁻¹ : ℝ) : ℂ)
  let z := fun x => v x * (Complex.I * ((R * q x : ℝ) : ℂ))
  have dv (x) (hx : x ∈ uIcc a b) : HasDerivAt v (z x) x := osc_deriv (phase x hx)
  have dw (x) (hx : x ∈ uIcc a b) : HasDerivAt w (d x : ℂ) x := (df x hx).ofReal_comp
  have cv : ContinuousOn v (uIcc a b) := fun x hx => (dv x hx).continuousAt.continuousWithinAt
  have cw : ContinuousOn w (uIcc a b) := fun x hx => (dw x hx).continuousAt.continuousWithinAt
  have cz : ContinuousOn z (uIcc a b) := by unfold z; fun_prop
  have id := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt cw cv
    (fun x hx => dw x (Ioo_subset_Icc_self hx))
    (fun x hx => dv x (Ioo_subset_Icc_self hx))
    (Complex.continuous_ofReal.comp_continuousOn hd).intervalIntegrable cz.intervalIntegrable
  have eq : (∫ x in a..b, w x * z x) = (Complex.I * R) * integralWave a b u φ := by
    rw [integralWave, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    have n : (q x : ℂ) ≠ 0 := by exact_mod_cast nz x hx
    unfold w z v
    push_cast
    field_simp
  rw [eq,show w b = 0 by simp only [w,edge.2,Complex.ofReal_zero],show w a = 0 by simp only [w,edge.1,Complex.ofReal_zero],
    zero_mul,zero_mul,sub_zero,zero_sub] at id
  have h := congrArg norm id
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,norm_neg] at h
  exact h

/-- Uniform nonstationary phase with an arbitrary scale R, for a real cutoff. -/
theorem nonstationary {q φ : ι → ℝ → ℝ} {R : ι → ℝ} {δ : ℝ}
    (hd : 0 < δ) (pos : ∀ i, 0 < R i)
    (gap : ∀ i, ∀ x ∈ uIcc a b, δ ≤ ‖q i x‖)
    (phase : ∀ i, ∀ x ∈ uIcc a b, HasDerivAt (φ i) (R i * q i x) x)
    (amp : Regular a b True n f) (reg : Regular a b False n q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖integralWave a b (f i) (φ i)‖ ≤ C / (R i)^n := by
  induction n generalizing f with
  | zero =>
    rw [Regular] at amp
    obtain ⟨C,hc,bd⟩ := amp.2.1
    refine ⟨C*|b-a|,by positivity,fun i => ?_⟩
    rw [pow_zero,div_one]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [norm_mul,osc_norm,mul_one,Complex.norm_real]
    exact bd i x (uIoc_subset_uIcc hx)
  | succ n ih =>
    have prod := amp.mul (reg.inv hd gap)
    obtain ⟨d,dreg,df⟩ := prod.2
    obtain ⟨C,hc,bd⟩ := ih dreg reg.1
    refine ⟨C,hc,fun i => ?_⟩
    have rg := reg.zero
    have rd := dreg.zero
    have rp := prod.zero
    rw [Regular] at rg rd rp
    have h := by_parts (rg.1 i)
      (fun x hx => norm_pos_iff.mp (hd.trans_le (gap i x hx)))
      (phase i) (rd.1 i) (df i) (rp.2.2 trivial i)
    rw [Real.norm_eq_abs,abs_of_pos (pos i)] at h
    rw [le_div_iff₀ (pow_pos (pos i) _), pow_succ, mul_comm ((R i)^n),
      ← mul_assoc, mul_comm _ (R i), h]
    exact (le_div_iff₀ (pow_pos (pos i) _)).mp (bd i)

/-- Normalize the guard by H + |n-s|, so one integration argument works
both just outside the window and arbitrarily far out on the lattice. -/
theorem phase_gap {H t v v₀ h B : ℝ} (hh : 0 < H) (hp : 0 < h) (hb : 0 ≤ B)
    (speed : |v| ≤ B) (guard : h*H/2 ≤ |t-H*v₀|) (variation : |v-v₀| ≤ h/4) :
    h / (h + 4*(1+B)) ≤ |(t-H*v)/(H+|t|)| := by
  have d : h*H/4 ≤ |t-H*v| := by
    have w := abs_sub_le (t-H*v₀) (t-H*v) 0
    rw [sub_zero, sub_zero,show t-H*v₀-(t-H*v) = H*(v-v₀) by ring,
      abs_mul,abs_of_pos hh] at w
    nlinarith
  have e : |t| ≤ |t-H*v| + H*B := by
    have w := abs_sub_le t (H*v) 0
    rw [sub_zero,sub_zero,abs_mul,abs_of_pos hh] at w
    nlinarith
  rw [abs_div,abs_of_pos (by positivity : 0 < H+|t|),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left d (show 0 ≤ 1+B by positivity),
    mul_le_mul_of_nonneg_left e hp.le]

lemma regular_ratio (c : ι → ℝ) (bound : ∀ i, |c i| ≤ 1) :
    Regular a b False n (fun i _ => c i) := by
  induction n with
  | zero => exact ⟨fun _ => continuousOn_const,
      ⟨1,zero_le_one,fun i _ _ => by simpa using bound i⟩,fun h => h.elim⟩
  | succ n ih => exact ⟨ih,_,regular_const 0,fun i x _ => hasDerivAt_const x (c i)⟩

/-- Here t = n-s, v = label times group delay, v₀ its band center.
The index can run over all admissible triples (H,n,s) at once. -/
theorem guarded_kernel {H t v₀ : ι → ℝ} {v φ : ι → ℝ → ℝ} {h : ℝ}
    (hh : 0 < h) (pos : ∀ i, 0 < H i)
    (guard : ∀ i, h*H i/2 ≤ |t i-H i*v₀ i|)
    (variation : ∀ i, ∀ x ∈ uIcc a b, |v i x-v₀ i| ≤ h/4)
    (phase : ∀ i, ∀ x ∈ uIcc a b,
      HasDerivAt (φ i) (2*Real.pi*(t i-H i*v i x)) x)
    (amp : Regular a b True n f) (reg : Regular a b False n v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖integralWave a b (f i) (φ i)‖ ≤
      C / (H i+|t i|)^n := by
  let R i := H i+|t i|
  have pr (i) : 0 < R i := add_pos_of_pos_of_nonneg (pos i) (abs_nonneg _)
  let q := fun i x => (t i/R i + (-H i/R i)*v i x)*(2*Real.pi)
  have eq (i x) : q i x = (t i-H i*v i x)/R i * (2*Real.pi) := by
    unfold q; ring
  have rg : Regular a b False n q := by
    apply Regular.mul _ (regular_const _)
    apply Regular.add
    · apply regular_ratio
      intro i
      rw [abs_div,abs_of_pos (pr i),div_le_iff₀ (pr i),one_mul]
      exact le_add_of_nonneg_left (pos i).le
    · apply Regular.mul _ reg
      apply regular_ratio
      intro i
      rw [abs_div,abs_neg,abs_of_pos (pos i),abs_of_pos (pr i),div_le_iff₀ (pr i),one_mul]
      exact le_add_of_nonneg_right (abs_nonneg _)
  have rz := reg.zero
  rw [Regular] at rz
  obtain ⟨B,hB,bd⟩ := rz.2.1
  refine nonstationary (q := q) (R := R)
    (show 0 < h/(h+4*(1+B))*(2*Real.pi) by positivity) pr ?_ ?_ amp rg
  · intro i x hx
    rw [Real.norm_eq_abs,eq,abs_mul,abs_of_pos (show 0 < 2*Real.pi by positivity)]
    exact mul_le_mul_of_nonneg_right (phase_gap (pos i) hh hB (bd i x hx)
      (guard i) (variation i x hx)) (by positivity)
  · intro i x hx
    rw [eq,show R i * ((t i-H i*v i x)/R i * (2*Real.pi)) =
      2*Real.pi*(t i-H i*v i x) by have := pr i; field_simp]
    exact phase i x hx

end Chirp
#print axioms Chirp.guarded_kernel
#print axioms Chirp.nonstationary
#print axioms Chirp.phase_gap
