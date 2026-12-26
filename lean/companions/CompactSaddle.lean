import Reference
open scoped ContDiff
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Expansion

variable {B : ℝ × ℝ → ℂ} {K U : Set ℝ}

def freqJet (B : ℝ × ℝ → ℂ) (n : ℕ) (v x : ℝ) :=
  partialV B n (x,v)

lemma jet_smooth (h : ContDiff ℝ ∞ B) (n : ℕ) :
    ContDiff ℝ ∞ (fun y : ℝ × ℝ => freqJet B n y.1 y.2) := by
  have hc : ContDiff ℝ ∞ (partialV B n) := contDiff_iff_contDiffAt.mpr
    (fun x => smooth_partial isOpen_univ (fun _ _ => h.contDiffAt) n x (mem_univ x))
  exact hc.comp (show ContDiff ℝ ∞ (fun x : ℝ × ℝ => (x.2,x.1)) by fun_prop)

lemma mixed_bounded_dom (h : ContDiff ℝ ∞ B) (hk : IsCompact K)
    (supp : ∀ x ∉ K, ∀ v, B (x,v) = 0) (hu : IsCompact (closure U)) (n j : ℕ) :
    ∃ W : ℝ → ℝ, Integrable W ∧ (∃ C : ℝ, 0 ≤ C ∧ ∀ x, W x ≤ C) ∧
    ∀ v ∈ U, ∀ x,
      ‖iteratedDeriv j (freqJet B n v) x‖ ≤ W x := by
  let g := fun y : ℝ × ℝ => freqJet B n y.1 y.2
  have c : Continuous (partialV g j) := continuous_iff_continuousAt.mpr
    fun y => (smooth_partial isOpen_univ (fun _ _ => (jet_smooth h n).contDiffAt) j y
      (mem_univ y)).continuousAt
  obtain ⟨C,b⟩ := (hu.prod hk).exists_bound_of_continuousOn c.continuousOn
  refine ⟨K.indicator (fun _ => C),
    (integrableOn_const hk.measure_lt_top.ne).integrable_indicator hk.measurableSet,?_,?_⟩
  · refine ⟨max C 0,le_max_right _ _,?_⟩
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]; exact le_max_left _ _
    rw [indicator_of_notMem hx]; exact le_max_right _ _
  intro v hv x
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
    exact b (v,x) ⟨subset_closure hv,hx⟩
  have e : freqJet B n v =ᶠ[𝓝 x] 0 := by
    filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hx] with y hy
    have he : (fun w => B (y,w)) = 0 := funext (supp y hy)
    simp [freqJet,partialV,he]
  rw [e.iteratedDeriv_eq j,indicator_of_notMem hx]
  simp

lemma mixed_dom (h : ContDiff ℝ ∞ B) (hk : IsCompact K)
    (supp : ∀ x ∉ K, ∀ v, B (x,v) = 0) (hu : IsCompact (closure U)) (n j : ℕ) :
    ∃ W : ℝ → ℝ, Integrable W ∧ ∀ v ∈ U, ∀ x,
      ‖iteratedDeriv j (freqJet B n v) x‖ ≤ W x := by
  obtain ⟨W,i,_,b⟩ := mixed_bounded_dom h hk supp hu n j
  exact ⟨W,i,b⟩

theorem compact_stationary (h : ContDiff ℝ ∞ B) (hk : IsCompact K)
    (supp : ∀ x ∉ K, ∀ v, B (x,v) = 0) (hu : IsOpen U) (hc : IsCompact (closure U))
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 0 < H → ∀ v ∈ U,
      ‖iteratedDeriv k (saddle H (fun w x => B (x,w))) v -
       iteratedDeriv k (fun w => phaseQuarter * B (0,w)) v‖ ≤ C/H := by
  choose W hi b using mixed_dom h hk supp hc
  let A := fun n => max (∫ x, W n 0 x) (∫ x, W n 4 x)
  have prof (n : ℕ) (v : ℝ) (hv : v ∈ U) : Profile (freqJet B n v) (A n) := by
    have hs : ContDiff ℝ ∞ (freqJet B n v) :=
      (jet_smooth h n).comp (show ContDiff ℝ ∞ (fun x : ℝ => (v,x)) by fun_prop)
    have i (m : ℕ) : Integrable (iteratedDeriv m (freqJet B n v)) := by
      have hh : ContDiff ℝ ∞ (iteratedDeriv m (freqJet B n v)) := by
        induction m with
        | zero => simpa
        | succ m ih => rw [iteratedDeriv_succ]; exact Term.smoothD ih
      exact (hi n m).mono' hh.continuous.aestronglyMeasurable (Eventually.of_forall (b n m v hv))
    refine ⟨hs,i,?_,?_⟩
    · have e := integral_mono (i 0).norm (hi n 0) (b n 0 v hv)
      exact (show (∫ x, ‖freqJet B n v x‖) ≤ ∫ x, W n 0 x by simpa using e).trans (le_max_left _ _)
    · exact (integral_mono (i 4).norm (hi n 4) (b n 4 v hv)).trans (le_max_right _ _)
  have dom (n : ℕ) : ∃ Y : ℝ → ℝ, Integrable Y ∧ ∀ v ∈ U, ∀ x, ‖freqJet B n v x‖ ≤ Y x :=
    ⟨W n 0,hi n 0,by simpa using b n 0⟩
  have diff (n : ℕ) (v : ℝ) (_ : v ∈ U) (x : ℝ) :
      HasDerivAt (fun w => freqJet B n w x) (freqJet B (n+1) v x) v := by
    have hs : ContDiff ℝ ∞ (fun w => freqJet B n w x) :=
      (jet_smooth h n).comp (show ContDiff ℝ ∞ (fun w : ℝ => (w,x)) by fun_prop)
    unfold freqJet partialV
    rw [iteratedDeriv_succ]
    exact (hs.differentiable (by simp) v).hasDerivAt
  refine ⟨max (8*Real.pi^2*A k) 0,le_max_right _ _,?_⟩
  intro H hh v hv
  have e := uniform_saddle hu (freqJet B) A prof dom diff hh k hv
  rw [show freqJet B 0 = fun w x => B (x,w) by ext; simp [freqJet,partialV]] at e
  exact e.trans (div_le_div_of_nonneg_right (le_max_left _ _) hh.le)

/-- Completing the square in the quadratic chirp, with the paper's 2π convention. -/
theorem quadratic_phase {α : ℝ} (ha : 0 < α) (H v u : ℝ) :
    oscillation (2*Real.pi*H*(α*u^2/2-v*u)) =
      oscillation (2*Real.pi*H*(-v^2/(2*α))) *
      gauss (-H*Complex.I) (Real.sqrt α*(u-v/α)) := by
  unfold gauss oscillation
  rw [← Complex.exp_add]
  congr 1
  push_cast
  rw [mul_pow,show (Real.sqrt α:ℂ)^2 = α by exact_mod_cast Real.sq_sqrt ha.le]
  have ne : (α:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp
  ring


def quadProfile (α : ℝ) (a χ : ℝ → ℂ) (y : ℝ × ℝ) :=
  (Real.sqrt α:ℂ)⁻¹ * (a (y.1/Real.sqrt α+y.2/α) * χ y.1)

theorem quadratic_integral {α : ℝ} (ha : 0 < α) (H v : ℝ) (a χ : ℝ → ℂ) :
    (Real.sqrt H:ℂ) * (∫ u : ℝ, oscillation (2*Real.pi*H*(α*u^2/2-v*u)) *
      (a u * χ (Real.sqrt α*(u-v/α)))) =
    oscillation (2*Real.pi*H*(-v^2/(2*α))) *
      saddle H (fun w x => quadProfile α a χ (x,w)) v := by
  let G := fun x => gauss (-H*Complex.I) x * (a (x/Real.sqrt α+v/α) * χ x)
  have hs := Real.sqrt_pos.mpr ha
  have e (u : ℝ) : oscillation (2*Real.pi*H*(α*u^2/2-v*u)) *
      (a u * χ (Real.sqrt α*(u-v/α))) =
      oscillation (2*Real.pi*H*(-v^2/(2*α))) * G (Real.sqrt α*(u-v/α)) := by
    rw [quadratic_phase ha]
    unfold G
    rw [mul_div_cancel_left₀ _ hs.ne',sub_add_cancel,mul_assoc]
  have s := integral_sub_right_eq_self (μ := volume) (fun x => G (Real.sqrt α*x)) (v/α)
  rw [Measure.integral_comp_mul_left G,abs_of_pos (inv_pos.mpr hs),Complex.real_smul,
    Complex.ofReal_inv] at s
  have id : weighted (-H*Complex.I) (fun x => quadProfile α a χ (x,v)) =
      (Real.sqrt α:ℂ)⁻¹ * ∫ x, G x := by
    unfold weighted
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    unfold G quadProfile
    ring
  simp_rw [e]
  rw [integral_const_mul,s,saddle,id]
  ring

theorem quadratic_uniform {α : ℝ} (_ha : 0 < α) {a χ : ℝ → ℂ}
    (smooth : ContDiff ℝ ∞ a) (cut : ContDiff ℝ ∞ χ)
    (hk : IsCompact K) (supp : ∀ x ∉ K, χ x = 0) (one : χ 0 = 1)
    (hu : IsOpen U) (hc : IsCompact (closure U)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 0 < H → ∀ v ∈ U,
      ‖iteratedDeriv k (saddle H (fun w x => quadProfile α a χ (x,w))) v -
       iteratedDeriv k (fun w => phaseQuarter * (a (w/α) / Real.sqrt α)) v‖ ≤ C/H := by
  have hs : ContDiff ℝ ∞ (quadProfile α a χ) := by
    unfold quadProfile
    fun_prop
  have e := compact_stationary hs hk (fun x hx v => by simp [quadProfile,supp x hx]) hu hc k
  have id : (fun w => phaseQuarter * quadProfile α a χ (0,w)) =
      (fun w => phaseQuarter * (a (w/α) / Real.sqrt α)) := by
    funext w
    simp [quadProfile,one,div_eq_mul_inv,mul_comm]
  rw [id] at e
  exact e

end Expansion
#print axioms Chirp.Expansion.quadratic_integral
#print axioms Chirp.Expansion.quadratic_uniform
end Chirp
#print axioms Chirp.Expansion.mixed_dom
#print axioms Chirp.Expansion.compact_stationary
#print axioms Chirp.Expansion.quadratic_phase
