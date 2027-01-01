import ScheduleLayers

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Schedule

namespace Layers
variable {q : ℝ → ℝ} {W : ℕ → ℝ → ℝ} (a : Layers q W) {b : ℝ}
include a

lemma test_int (k : ℕ) (b : ℝ) :
    IntegrableOn (fun v => if b < W k v then portion q k v else 0) (Ioo (0:ℝ) 1) := by
  rw [show (fun v => if b < W k v then portion q k v else 0) =
    {v | b < W k v}.indicator (portion q k) by ext; simp [Set.indicator]]
  exact (a.portion_int k).indicator (measurableSet_lt measurable_const (a.mw k))

lemma tie_int (k : ℕ) (b : ℝ) :
    IntegrableOn (fun v => if W k v = b then portion q k v else 0) (Ioo (0:ℝ) 1) := by
  rw [show (fun v => if W k v = b then portion q k v else 0) =
    {v | W k v = b}.indicator (portion q k) by ext; simp [Set.indicator]]
  exact (a.portion_int k).indicator (measurableSet_eq_fun (a.mw k) measurable_const)

theorem no_ties_iff : NoTies q W ↔ ∀ k : ℕ, ∀ b : ℝ, 0 < b →
    ∀ᵐ v ∂volume.restrict (Ioo (0:ℝ) 1), W k v = b → portion q k v = 0 := by
  have h (k : ℕ) (b : ℝ) := integral_eq_zero_iff_of_nonneg_ae
    (f := fun v => if W k v = b then portion q k v else 0) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      exact ite_nonneg (a.portion_nonneg k hv) le_rfl) (a.tie_int k b)
  unfold NoTies
  simp only [h,EventuallyEq,Pi.zero_apply,ite_eq_right_iff]

theorem weak_gap (k : ℕ) (b : ℝ) :
    weak q W k b = strict q W k b +
      ∫ v in Ioo (0:ℝ) 1, if W k v = b then portion q k v else 0 := by
  rw [weak,strict,add_assoc,← integral_add (a.test_int k b) (a.tie_int k b)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v _
  dsimp only
  rcases lt_trichotomy (W k v) b with h|h|h
  · simp [h.not_ge,h.not_gt,h.ne]
  · simp [h]
  simp [h,h.le,h.ne']

theorem coincide (nt : NoTies q W) (k : ℕ) (hb : 0 < b) :
    weak q W k b = strict q W k b := by
  rw [a.weak_gap,nt k b hb,add_zero]

theorem decreasing (k : ℕ) : Antitone (strict q W k) := by
  intro x y h
  refine add_le_add le_rfl (setIntegral_mono_on (a.test_int k y) (a.test_int k x)
    measurableSet_Ioo ?_)
  intro v hv
  split_ifs <;> first | rfl | exact a.portion_nonneg k hv | linarith

lemma limit_of_tests (k : ℕ) (l : Filter ℝ) [l.IsCountablyGenerated]
    (g : ℝ → ℝ) (h : ∀ᵐ v ∂volume.restrict (Ioo (0:ℝ) 1), ∀ᶠ b in l,
      (if b < W k v then portion q k v else 0) = g v) :
    Tendsto (strict q W k) l (𝓝 (level q k + ∫ v in Ioo (0:ℝ) 1, g v)) := by
  unfold strict
  apply tendsto_const_nhds.add
  apply tendsto_integral_filter_of_dominated_convergence (fun v => ‖portion q k v‖)
  · exact Eventually.of_forall fun b => (a.test_int k b).aestronglyMeasurable
  · exact Eventually.of_forall fun b => Eventually.of_forall fun v => by split <;> simp
  · exact (a.portion_int k).norm
  filter_upwards [h] with v e
  exact tendsto_const_nhds.congr' (e.mono fun _ r => r.symm)

theorem strict_zero (k : ℕ) : strict q W k 0 = level q (k+1) := by
  rw [strict,← a.jump k]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  rcases (a.portion_nonneg k hv).eq_or_lt with h|h
  · simp [← h]
  exact if_pos (a.positive k v hv h)

theorem small (k : ℕ) : Tendsto (strict q W k) (𝓝[>] 0) (𝓝 (level q (k+1))) := by
  rw [← a.jump k]
  apply a.limit_of_tests
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  rcases (a.portion_nonneg k hv).eq_or_lt with h|h
  · simp [← h]
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (a.positive k v hv h))] with x hx
  exact if_pos hx

theorem large (k : ℕ) : Tendsto (strict q W k) atTop (𝓝 (level q k)) := by
  have h := a.limit_of_tests k atTop (fun _ => 0) (by
    apply Eventually.of_forall
    intro v
    filter_upwards [eventually_ge_atTop (W k v)] with b hb using if_neg hb.not_gt)
  simpa using h

theorem continuous (nt : NoTies q W) (k : ℕ) (hb : 0 < b) :
    ContinuousAt (strict q W k) b := by
  change Tendsto _ (𝓝 b) (𝓝 (strict q W k b))
  apply a.limit_of_tests
  filter_upwards [(a.no_ties_iff.mp nt k b hb)] with v h
  rcases lt_trichotomy (W k v) b with t|t|t
  · filter_upwards [lt_mem_nhds t] with c hc
    rw [if_neg (not_lt.mpr (le_of_lt hc)),if_neg t.not_gt]
  · simp [h t]
  filter_upwards [gt_mem_nhds t] with c hc
  rw [if_pos hc,if_pos t]

theorem profile : Profile (level q) (strict q W) :=
  ⟨a.limit,a.decreasing,a.strict_zero,a.small,a.large⟩

lemma continuousCurves (nt : NoTies q W) : ContinuousCurves (strict q W) :=
  fun k _ hb => (a.continuous nt k hb).continuousWithinAt

end Layers

end Schedule
end Chirp
#print axioms Chirp.Schedule.Layers.no_ties_iff
#print axioms Chirp.Schedule.Layers.weak_gap
#print axioms Chirp.Schedule.Layers.coincide
#print axioms Chirp.Schedule.Layers.decreasing
#print axioms Chirp.Schedule.Layers.strict_zero
#print axioms Chirp.Schedule.Layers.small
#print axioms Chirp.Schedule.Layers.large
#print axioms Chirp.Schedule.Layers.continuous
#print axioms Chirp.Schedule.Layers.profile
