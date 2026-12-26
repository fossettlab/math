import ActiveAliases
import ChirpTaps

open scoped ContDiff
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Expansion

/-- The closed frequency interval lies inside the sweep. -/
structure SaddleBand (α s t : ℝ) : Prop where
  pos : 0 < α
  lo : 0 < s
  hi : t < α

namespace SaddleBand
variable {α s t v x r : ℝ} (B : SaddleBand α s t)

def margin (α s t : ℝ) := min s (α-t)

include B

lemma margin_pos : 0 < margin α s t :=
  lt_min B.lo (sub_pos.mpr B.hi)

/-- In the completed-square coordinate X = √α (x - v/α), the outer radius
corresponds to half the minimum frequency margin. -/
def bump : ContDiffBump (0:ℝ) :=
  ⟨margin α s t / 4 / Real.sqrt α,margin α s t / 2 / Real.sqrt α,
    div_pos (div_pos B.margin_pos (by norm_num)) (Real.sqrt_pos.mpr B.pos),
    div_lt_div_of_pos_right (by linarith [B.margin_pos]) (Real.sqrt_pos.mpr B.pos)⟩

def window (X : ℝ) : ℂ := B.bump X

def coordinate (α : ℝ) (y : ℝ × ℝ) := Real.sqrt α * (y.1-y.2/α)

def complement (a : ℝ → ℂ) (y : ℝ × ℝ) :=
  a y.1 * (1 - B.window (coordinate α y))

lemma window_smooth : ContDiff ℝ ∞ B.window :=
  Complex.ofRealCLM.contDiff.comp B.bump.contDiff

lemma window_one (X : ℝ) (h : |X| ≤ B.bump.rIn) : B.window X = 1 := by
  rw [window,B.bump.one_of_mem_closedBall,Complex.ofReal_one]
  rwa [Metric.mem_closedBall,Real.dist_eq,sub_zero]

lemma window_zero (X : ℝ) (h : B.bump.rOut ≤ |X|) : B.window X = 0 := by
  rw [window,B.bump.zero_of_le_dist,Complex.ofReal_zero]
  rwa [Real.dist_eq,sub_zero]

lemma distance (x v : ℝ) :
    |coordinate α (x,v)| * Real.sqrt α = |α*x-v| := by
  rw [← abs_of_pos (Real.sqrt_pos.mpr B.pos),← abs_mul]
  congr 1
  unfold coordinate
  dsimp
  rw [mul_right_comm,← sq,Real.sq_sqrt B.pos.le,mul_sub,mul_div_cancel₀ _ B.pos.ne']

theorem hole (a : ℝ → ℂ) (y : ℝ × ℝ) (hy : α*y.1 = y.2) :
    B.complement a =ᶠ[𝓝 y] 0 := by
  have c : Continuous (fun z : ℝ × ℝ => |α*z.1-z.2|) := by fun_prop
  have small : |α*y.1-y.2| < margin α s t/4 := by
    rw [hy,sub_self,abs_zero]
    have := B.margin_pos
    positivity
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds small)] with z hz
  have h : |coordinate α z| ≤ B.bump.rIn :=
    (le_div_iff₀ (Real.sqrt_pos.mpr B.pos)).mpr ((B.distance z.1 z.2).trans_le (le_of_lt hz))
  simp [complement,B.window_one _ h]

theorem edge (a : ℝ → ℂ) (hv : v ∈ Icc s t) :
    slice (B.complement a) v =ᶠ[𝓝 0] a := by
  have dist : margin α s t/2 < |α*0-v| := by
    rw [mul_zero,zero_sub,abs_neg,abs_of_pos (B.lo.trans_le hv.1)]
    unfold margin
    linarith [B.lo,hv.1,min_le_left s (α-t)]
  have c : Continuous (fun x : ℝ => |α*x-v|) := by fun_prop
  filter_upwards [c.continuousAt.eventually (lt_mem_nhds dist)] with x hx
  have h : B.bump.rOut ≤ |coordinate α (x,v)| :=
    (div_le_iff₀ (Real.sqrt_pos.mpr B.pos)).mpr ((le_of_lt hx).trans_eq (B.distance x v).symm)
  simp [slice,complement,B.window_zero _ h]

theorem inside (hv : v ∈ Icc s t) (h : B.window (coordinate α (x,v)) ≠ 0) :
    x ∈ Ioo (0:ℝ) 1 := by
  have lt : |coordinate α (x,v)| < margin α s t/2/Real.sqrt α :=
    lt_of_not_ge fun e => h (B.window_zero _ e)
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr B.pos),B.distance] at lt
  obtain ⟨l,u⟩ := abs_lt.mp lt
  unfold margin at l u
  constructor
  · exact pos_of_mul_pos_right (by linarith [hv.1,B.lo,min_le_left s (α-t)] : 0 < α*x) B.pos.le
  · apply lt_of_mul_lt_mul_left _ B.pos.le
    linarith [hv.2,B.hi,min_le_right s (α-t)]

lemma complement_smooth {a : ℝ → ℂ} (h : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (B.complement a) := by
  have c : ContDiff ℝ ∞ (coordinate α) := by unfold coordinate; fun_prop
  exact (h.comp contDiff_fst).mul (contDiff_const.sub (B.window_smooth.comp c))

/-- The same outer extension used on inactive frequencies has speed below one. -/
theorem activeCut (hr : α < r) (hr' : r < 1) :
    ActiveCut (fun x => α*x) (taper B.pos hr) (B.complement (taper B.pos hr))
      (extraRadius α r) s t := by
  refine ⟨linear_smooth α,mul_zero _,taper_smooth B.pos hr,taper_zero B.pos hr,?_,
    B.lo,B.hi.trans (hr.trans hr'),B.complement_smooth (taper_smooth B.pos hr),?_,
    B.hole _,fun _ hv => B.edge _ hv⟩
  · intro u hu
    exact ⟨mul_nonneg B.pos.le hu.1,(mul_le_mul_of_nonneg_left hu.2 B.pos.le).trans
      ((radius_lt B.pos hr).trans hr').le⟩
  · intro u hu w
    have h : extraRadius α r ≤ |u| := le_of_not_gt fun e => hu (abs_le.mp e.le)
    have hz : taper B.pos hr u = 0 := by
      rw [taper,(taperBump B.pos hr).zero_of_le_dist,Complex.ofReal_zero]
      rw [Real.dist_eq,sub_zero]
      exact h
    simp only [complement,hz,zero_mul]

/-- Mixed derivative bounds for the actual complementary chirp and quotient. -/
theorem mixed_bounds (hr : α < r) (hr' : r < 1) (n k j : ℕ) :
    let p := fun x : ℝ => α*x
    let A := B.complement (taper B.pos hr)
    ∃ W : ℝ → ℝ, Integrable W ∧ (∃ C : ℝ, 0 ≤ C ∧ ∀ x, W x ≤ C) ∧
    ∀ v ∈ Icc s t, ∀ x,
      ‖iteratedDeriv j (freqJet (movingStage p A n) k v) x‖ +
      ‖iteratedDeriv j (freqJet (movingQuotient p A n) k v) x‖ ≤ W x := by
  have D := B.activeCut hr hr'
  exact moving_jets D.speed D.joint D.hole isCompact_Icc D.supp isCompact_Icc n k j

/-- For unit amplitude the centered oscillatory integral is independent of v. -/
def gain (H : ℝ) :=
  saddle H (fun w u => quadProfile α (fun _ => 1) B.window (u,w)) 0

def carrier (α H v : ℝ) := oscillation (2*Real.pi*H*(-v^2/(2*α)))

lemma core_eq {a : ℝ → ℂ} (one : ∀ x ∈ Icc (0:ℝ) 1, a x = 1)
    (hv : v ∈ Icc s t) (u : ℝ) :
    (a - slice (B.complement a) v) u = B.window (coordinate α (u,v)) := by
  by_cases h : B.window (coordinate α (u,v)) = 0
  · simp [slice,complement,h]
  have m := B.inside hv h
  simp [slice,complement,one u ⟨m.1.le,m.2.le⟩]

theorem interior_exact {a : ℝ → ℂ} (one : ∀ x ∈ Icc (0:ℝ) 1, a x = 1)
    (hv : v ∈ Icc s t) (H : ℝ) :
    (Real.sqrt H:ℂ) * interiorPart a (B.complement a) (quadratic α) H v =
      carrier α H v * B.gain H := by
  have eq := quadratic_integral B.pos H v (fun _ => 1) B.window
  apply Eq.trans _ eq
  congr 1
  unfold interiorPart half
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply integral_congr_ae
    filter_upwards with u
    rw [B.core_eq one hv,one_mul,mul_comm]
    rfl
  · intro u hu
    have e : B.window (coordinate α (u,v)) = 0 :=
      by_contra fun h => hu (B.inside hv h).1
    rw [B.core_eq one hv,e,zero_mul]

/-- The exact factor is retained in the expansion. Its leading value is
only used here to estimate the slow factor. -/
theorem gain_rate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 0 < H →
      ‖B.gain H - phaseQuarter / Real.sqrt α‖ ≤ C/H := by
  have supp (X : ℝ) (hx : X ∉ Icc (-B.bump.rOut) B.bump.rOut) : B.window X = 0 :=
    B.window_zero X (le_of_not_gt fun e => hx (abs_le.mp e.le))
  have one := B.window_one 0 (by rw [abs_zero]; exact B.bump.rIn_pos.le)
  have hc : IsCompact (closure (Ioo (0:ℝ) α)) := by
    rw [closure_Ioo B.pos.ne]
    exact isCompact_Icc
  obtain ⟨C,hc',bd⟩ := quadratic_uniform B.pos (contDiff_const (c := (1:ℂ)))
    B.window_smooth isCompact_Icc supp one isOpen_Ioo hc 0
  refine ⟨C,hc',?_⟩
  intro H hH
  have e := bd H hH (α/2) ⟨by linarith [B.pos],by linarith [B.pos]⟩
  rw [iteratedDeriv_zero,iteratedDeriv_zero,← mul_div_assoc,mul_one] at e
  exact e

theorem active_chirp_on (hr : α < r) (hr' : r < 1) {N : ℕ} (hn : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 0 < H → ∀ v ∈ Icc s t,
      ‖chirpSymbol (taper B.pos hr) α H v -
        (carrier α H v * B.gain H + chirpEndpoint α H N v)‖ ≤
        C*Real.sqrt H/(H:ℝ)^(N+1) := by
  have D := B.activeCut hr hr'
  obtain ⟨C,hc,bd⟩ := D.expansion (quadratic_deriv α) (by simp [quadratic]) hn
  have one : ∀ x ∈ Icc (0:ℝ) 1, taper B.pos hr x = 1 := fun x hx =>
    taper_one B.pos hr (by rw [abs_of_nonneg hx.1]; exact hx.2)
  have e : taper B.pos hr =ᶠ[𝓝 0] fun _ => (1:ℂ) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) zero_lt_one] with u hu
    exact taper_one B.pos hr (abs_le.mpr ⟨hu.1.le,hu.2.le⟩)
  refine ⟨C,hc,?_⟩
  intro H hH v hv
  rw [chirp_lift one,← B.interior_exact one hv,chirpEndpoint,
    ← tapEndpoint_congr D.speed D.smooth contDiff_const D.p0 e H N
      (D.lo.trans_le hv.1) (hv.2.trans_lt D.hi)]
  exact bd H (by exact_mod_cast hH) v hv

end SaddleBand

end Expansion
end Chirp
#print axioms Chirp.Expansion.SaddleBand.hole
#print axioms Chirp.Expansion.SaddleBand.edge
#print axioms Chirp.Expansion.SaddleBand.inside
#print axioms Chirp.Expansion.SaddleBand.activeCut
#print axioms Chirp.Expansion.SaddleBand.mixed_bounds
#print axioms Chirp.Expansion.SaddleBand.interior_exact
#print axioms Chirp.Expansion.SaddleBand.gain_rate
#print axioms Chirp.Expansion.SaddleBand.active_chirp_on
