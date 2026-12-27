import ScheduleFormula

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Schedule

variable {q : ℝ → ℝ} {W : ℕ → ℝ → ℝ} {L U : ℕ → ℝ → ℝ}
  {e t y : ℕ → ℝ} {B x : ℝ}

/-- A fixed lower comparison below the next plateau. The schedule
is allowed to be zero, even identically zero. -/
theorem small_ratio_lower (a : Layers q W) (s : Shrinks e)
    (l : Lower (level q 0) B (strict q W) e L) (nn : ∀ᶠ H in atTop, 0 ≤ t H)
    (k : ℕ) (ht : Tendsto (fun H => t H / e H^(k+1)) atTop (𝓝 0))
    (hx : x < level q (k+1)) : ∀ᶠ H in atTop, x < L H (t H) := by
  obtain ⟨b,hb,h⟩ := ((show ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b from self_mem_nhdsWithin).and
    ((a.small k).eventually (lt_mem_nhds hx))).exists
  filter_upwards [nn,s.pos,l.critical k b hb x h,ht.eventually (gt_mem_nhds hb)]
    with H hn he g r
  have d := (div_lt_iff₀ (pow_pos he (k+1))).mp r
  exact g.trans_le (l.anti H hn (hn.trans d.le) d.le)

namespace Layers
variable (a : Layers q W)
include a

theorem weak_large (k : ℕ) : Tendsto (weak q W k) atTop (𝓝 (level q k)) := by
  have r := tendsto_id.atTop_div_const (show (0:ℝ) < 2 by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (a.large k) ((a.large k).comp r)
  · apply Eventually.of_forall
    intro b
    rw [a.weak_gap]
    apply le_add_of_nonneg_right
    apply setIntegral_nonneg measurableSet_Ioo
    exact fun v hv => ite_nonneg (a.portion_nonneg k hv) le_rfl
  filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
  have m : IntegrableOn (fun v => if b ≤ W k v then portion q k v else 0) (Ioo (0:ℝ) 1) := by
    rw [show (fun v => if b ≤ W k v then portion q k v else 0) =
      {v | b ≤ W k v}.indicator (portion q k) by ext; simp [Set.indicator]]
    exact (a.portion_int k).indicator (measurableSet_le measurable_const (a.mw k))
  refine add_le_add le_rfl (setIntegral_mono_on m (a.test_int k (b/2)) measurableSet_Ioo ?_)
  intro v hv
  simp only [id_eq]
  split_ifs <;> first | rfl | exact a.portion_nonneg k hv | linarith

/-- The entire plateau comparison, including j=0 and non-power
schedules. Positive tie mass at fixed critical levels is permitted. -/
theorem between (s : Shrinks e) (hB : 0 < B)
    (l : Lower (level q 0) B (strict q W) e L) (u : Upper (weak q W) e U)
    (j : ℕ) (hp : ∀ᶠ H in atTop, 0 < t H)
    (lo : Tendsto (fun H => t H / e H^j) atTop (𝓝 0))
    (hi : Tendsto (fun H => e H^(j+1) / t H) atTop (𝓝 0))
    (hy : ∀ᶠ H in atTop, y H ∈ Icc (L H (t H)) (U H (t H))) :
    Tendsto y atTop (𝓝 (level q j)) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    cases j with
    | zero =>
      simp only [pow_zero,div_one] at lo
      filter_upwards [hp,hy,l.base x hx,lo.eventually (gt_mem_nhds hB)] with H p v d z
      exact (d.trans_le (l.anti H p.le hB.le z.le)).trans_le v.1
    | succ k =>
      filter_upwards [small_ratio_lower a s l (hp.mono fun _ h => h.le) k lo hx,hy] with H d v
      exact d.trans_le v.1
  intro x hx
  obtain ⟨b,hb,h⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((a.weak_large j).eventually (gt_mem_nhds hx))).exists
  have r := hi.const_mul b
  rw [mul_zero] at r
  filter_upwards [s.pos,hp,hy,u.critical j b hb x h,r.eventually (gt_mem_nhds zero_lt_one)]
    with H he p v z g
  rw [← mul_div_assoc,div_lt_iff₀ p,one_mul] at g
  exact (v.2.trans (u.anti H (mul_pos hb (pow_pos he _)) p g.le)).trans_lt z

/-- Below every fixed power the normalized dimensions tend to one,
including schedules which hit zero infinitely often. -/
theorem rapid (s : Shrinks e)
    (l : Lower (level q 0) B (strict q W) e L) (u : Upper (weak q W) e U)
    (nn : ∀ᶠ H in atTop, 0 ≤ t H)
    (ht : ∀ k : ℕ, 0 < k → Tendsto (fun H => t H / e H^k) atTop (𝓝 0))
    (hy : ∀ᶠ H in atTop, y H ∈ Icc (L H (t H)) (U H (t H))) :
    Tendsto y atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨k,hk⟩ := ((a.limit.comp (tendsto_add_atTop_nat 1)).eventually (lt_mem_nhds hx)).exists
    filter_upwards [hy,small_ratio_lower a s l nn k (ht _ (Nat.succ_pos k)) hk] with H v d
    exact d.trans_le v.1
  intro x hx
  filter_upwards [hy,nn,u.cap] with H v h c
  exact (v.2.trans (c _ h)).trans_lt hx

end Layers

end Schedule
end Chirp
#print axioms Chirp.Schedule.small_ratio_lower
#print axioms Chirp.Schedule.Layers.weak_large
#print axioms Chirp.Schedule.Layers.between
#print axioms Chirp.Schedule.Layers.rapid
