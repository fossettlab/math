import Inactive
import CompactSaddle

open scoped ContDiff
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Expansion

variable {p : ℝ → ℝ} {A : ℝ × ℝ → ℂ} {K V : Set ℝ}

/-- The first variable is position, the second is frequency. -/
def slice (A : ℝ × ℝ → ℂ) (v x : ℝ) := A (x,v)

lemma slice_zero {y : ℝ × ℝ} (h : A =ᶠ[𝓝 y] 0) :
    slice A y.2 =ᶠ[𝓝 y.1] 0 :=
  h.comp_tendsto (show Tendsto (fun x : ℝ => (x,y.2)) (𝓝 y.1) (𝓝 y) from
    continuousAt_id.prodMk_nhds continuousAt_const)

lemma slice_smooth (h : ContDiff ℝ ∞ A) (v : ℝ) : ContDiff ℝ ∞ (slice A v) :=
  h.comp (show ContDiff ℝ ∞ (fun x : ℝ => (x,v)) by fun_prop)

def movingStage (p : ℝ → ℝ) (A : ℝ × ℝ → ℂ) (n : ℕ) (y : ℝ × ℝ) :=
  amp p y.2 (slice A y.2) n y.1

def movingQuotient (p : ℝ → ℝ) (A : ℝ × ℝ → ℂ) (n : ℕ) (y : ℝ × ℝ) :=
  divideSpeed p y.2 (amp p y.2 (slice A y.2) n) y.1

lemma moving_zero (p : ℝ → ℝ) {y : ℝ × ℝ} (h : A =ᶠ[𝓝 y] 0) (n : ℕ) :
    movingStage p A n =ᶠ[𝓝 y] 0 ∧ movingQuotient p A n =ᶠ[𝓝 y] 0 := by
  have e : movingStage p A n =ᶠ[𝓝 y] 0 := by
    filter_upwards [h.eventuallyEq_nhds] with z hz
    exact (amp_zero (slice_zero hz) p z.2 n).eq_of_nhds
  refine ⟨e,?_⟩
  filter_upwards [e] with z hz
  change movingStage p A n z * _ * _ = 0
  rw [hz,Pi.zero_apply,zero_mul,zero_mul]

/-- Where the denominator vanishes, the moving quotient is locally zero
in both variables. This also holds after every integration by parts. -/
theorem moving_smooth (hp : ContDiff ℝ ∞ p) (h : ContDiff ℝ ∞ A)
    (hole : ∀ y : ℝ × ℝ, p y.1 = y.2 → A =ᶠ[𝓝 y] 0) (n : ℕ) :
    ContDiff ℝ ∞ (movingStage p A n) ∧ ContDiff ℝ ∞ (movingQuotient p A n) := by
  have step (m : ℕ) (hs : ContDiff ℝ ∞ (movingStage p A m)) :
      ContDiff ℝ ∞ (movingQuotient p A m) := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases he : p y.1 = y.2
    · exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
        (moving_zero p (hole y he) m).2
    have hd : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (p z.1:ℂ) - z.2) :=
      (Complex.ofRealCLM.contDiff.comp (hp.comp contDiff_fst)).sub
        (Complex.ofRealCLM.contDiff.comp contDiff_snd)
    have hn : (p y.1:ℂ) - y.2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he)
    exact (hs.contDiffAt.mul contDiffAt_const).mul (hd.contDiffAt.inv hn)
  induction n with
  | zero => exact ⟨h,step 0 h⟩
  | succ n ih =>
    have c : ContDiff ℝ ∞ (partialV (fun z : ℝ × ℝ => movingQuotient p A n (z.2,z.1)) 1) := by
      have g := ih.2.comp (show ContDiff ℝ ∞ (fun z : ℝ × ℝ => (z.2,z.1)) by fun_prop)
      exact contDiff_iff_contDiffAt.mpr fun x =>
        smooth_partial isOpen_univ (fun _ _ => g.contDiffAt) 1 x (mem_univ _)
    have eq : movingStage p A (n+1) = fun y =>
        -partialV (fun z : ℝ × ℝ => movingQuotient p A n (z.2,z.1)) 1 (y.2,y.1) := by
      funext y
      simp only [movingStage,amp,partialV,iteratedDeriv_one,movingQuotient]
    have e : ContDiff ℝ ∞ (movingStage p A (n+1)) := by
      rw [eq]
      exact (c.comp (show ContDiff ℝ ∞ (fun z : ℝ × ℝ => (z.2,z.1)) by fun_prop)).neg
    exact ⟨e,step _ e⟩

/-- One integrable majorant for both mixed derivatives throughout a compact
frequency set. n counts integrations, k frequency and j spatial derivatives. -/
theorem moving_jets (hp : ContDiff ℝ ∞ p) (h : ContDiff ℝ ∞ A)
    (hole : ∀ y : ℝ × ℝ, p y.1 = y.2 → A =ᶠ[𝓝 y] 0)
    (hk : IsCompact K) (supp : ∀ x ∉ K, ∀ v, A (x,v) = 0) (hv : IsCompact V)
    (n k j : ℕ) :
    ∃ W : ℝ → ℝ, Integrable W ∧ (∃ C : ℝ, 0 ≤ C ∧ ∀ x, W x ≤ C) ∧
    ∀ v ∈ V, ∀ x,
      ‖iteratedDeriv j (freqJet (movingStage p A n) k v) x‖ +
      ‖iteratedDeriv j (freqJet (movingQuotient p A n) k v) x‖ ≤ W x := by
  have e (x : ℝ) (hx : x ∉ K) (v : ℝ) : A =ᶠ[𝓝 (x,v)] 0 := by
    filter_upwards [continuous_fst.continuousAt.eventually
      (hk.isClosed.isOpen_compl.mem_nhds hx)] with z hz
    exact supp _ hz z.2
  obtain ⟨b,q⟩ := moving_smooth hp h hole n
  obtain ⟨U,hi,⟨C,hc,ub⟩,be⟩ := mixed_bounded_dom b hk (fun x hx v =>
    (moving_zero p (e x hx v) n).1.eq_of_nhds) hv.closure k j
  obtain ⟨W,hw,⟨D,hd,wb⟩,qe⟩ := mixed_bounded_dom q hk (fun x hx v =>
    (moving_zero p (e x hx v) n).2.eq_of_nhds) hv.closure k j
  exact ⟨U+W,hi.add hw,⟨C+D,by positivity,fun x => add_le_add (ub x) (wb x)⟩,
    fun v m x => add_le_add (be v m x) (qe v m x)⟩

theorem moving_mass (hp : ContDiff ℝ ∞ p) (h : ContDiff ℝ ∞ A)
    (hole : ∀ y : ℝ × ℝ, p y.1 = y.2 → A =ᶠ[𝓝 y] 0)
    (hk : IsCompact K) (supp : ∀ x ∉ K, ∀ v, A (x,v) = 0) (hv : IsCompact V)
    (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v ∈ V, (∫ x in Ioi (0:ℝ), ‖amp p v (slice A v) n x‖) ≤ M := by
  obtain ⟨W,hi,_,bd⟩ := moving_jets hp h hole hk supp hv n 0 0
  refine ⟨max (∫ x in Ioi (0:ℝ), W x) 0,le_max_right _ _,?_⟩
  intro v m
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall (fun x => norm_nonneg _))
    hi.integrableOn ?_) (le_max_left _ _)
  filter_upwards with x
  have b := (le_add_of_nonneg_right (norm_nonneg _)).trans (bd v m x)
  simpa only [freqJet,partialV,iteratedDeriv_zero,movingStage] using b

end Expansion
end Chirp
#print axioms Chirp.Expansion.moving_smooth
#print axioms Chirp.Expansion.moving_jets
#print axioms Chirp.Expansion.moving_mass
