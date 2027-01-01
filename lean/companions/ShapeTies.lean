import ShapeRatio

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Shape

open Schedule

lemma initial_increase {f : ℝ → ℝ} (h : ContDiffAt ℝ 1 f 0) (p : 0 < deriv f 0) :
    ∃ r : ℝ, 0 < r ∧ StrictMonoOn f (Ioo 0 r) := by
  have c : ContinuousAt (deriv f) 0 := (h.derivWithin (m := 0) (by norm_num)).continuousAt
  have e : ∀ᶠ u in 𝓝 (0:ℝ), ContDiffAt ℝ 1 f u ∧ 0 < deriv f u :=
    (h.eventually (by simp)).and (c.eventually (lt_mem_nhds p))
  obtain ⟨l,r,m,a⟩ := mem_nhds_iff_exists_Ioo_subset.mp e
  have u (t : ℝ) (ht : t ∈ Ioo 0 r) : ContDiffAt ℝ 1 f t ∧ 0 < deriv f t :=
    a (Ioo_subset_Ioo m.1.le le_rfl ht)
  exact ⟨r,m.2,strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun t ht => (u t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (u t (interior_subset ht)).2)⟩

namespace Sweep
variable (S : Sweep)

lemma denominator {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (k : ℕ) :
    S.weight k (S.p q) = ‖S.a 0‖^(k+1) / (chord (S.p q) * S.scale q^k) := by
  rw [S.weight_at hq,scale,div_pow,div_div,pow_succ' (chord _),mul_pow,mul_assoc]

/-- A single neighborhood of zero works for all orders. The
denominator factors as u(q) times (u(q)|g(q)|)^k. -/
theorem initial_decrease :
    ∃ r : ℝ, 0 < r ∧ ∀ k : ℕ, StrictAntiOn (fun t => S.weight k (S.p t)) (Ioo 0 r) := by
  have d : HasDerivAt chord (2*Real.pi) (S.p 0) := S.zero.symm ▸ chord_deriv
  have v := d.comp 0 (S.slope left)
  obtain ⟨l,hl,a⟩ := initial_increase
    ((chord_smooth _).comp 0 ((S.regular 0 left).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)))
    (by rw [v.deriv]; exact mul_pos (mul_pos two_pos Real.pi_pos) (S.rising _ left))
  obtain ⟨r,hr,b⟩ := initial_increase (S.scale_smooth left) S.scale_deriv_pos
  refine ⟨min 1 (min l r),lt_min zero_lt_one (lt_min hl hr),?_⟩
  intro k s hs t ht e
  have ms := lt_min_iff.mp hs.2
  have mt := lt_min_iff.mp ht.2
  have i : s ∈ Ioo (0:ℝ) 1 := ⟨hs.1,ms.1⟩
  have j : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1,mt.1⟩
  dsimp only
  rw [S.denominator i,S.denominator j]
  have us := chord_pos (S.inside i)
  have z := pow_pos (S.scale_pos i) k
  apply div_lt_div_of_pos_left (pow_pos (norm_pos_iff.mpr (S.nonzero _ left)) _)
    (mul_pos us z)
  exact mul_lt_mul_of_pos_of_nonneg'
    (a ⟨hs.1,(lt_min_iff.mp ms.2).1⟩ ⟨ht.1,(lt_min_iff.mp mt.2).1⟩ e)
    (pow_le_pow_left₀ (S.scale_pos i).le
      (b ⟨hs.1,(lt_min_iff.mp ms.2).2⟩ ⟨ht.1,(lt_min_iff.mp mt.2).2⟩ e).le k)
    z (chord_pos (S.inside j)).le

theorem eventual_singleton :
    ∀ᶠ j : ℕ in atTop, ∀ b : ℝ,
      {v | S.weight (j-1) v = b ∧ portion S.delay (j-1) v ≠ 0}.Subsingleton := by
  obtain ⟨r,hr,anti⟩ := S.initial_decrease
  filter_upwards [eventually_ge_atTop 2,point_small hr] with j hj h b
  rintro v ⟨ev,hv⟩ w ⟨ew,hw⟩
  obtain ⟨x,hx,rfl⟩ := S.chart_support hj hv
  obtain ⟨y,hy,rfl⟩ := S.chart_support hj hw
  exact congrArg S.p ((anti (j-1)).injOn
    ⟨(point_mem hj hx).1,h x hx⟩ ⟨(point_mem hj hy).1,h y hy⟩ (ev.trans ew.symm))

/-- Only finitely many orders can have a tie of positive mass.
The two curves agree at every later level. -/
theorem eventual_agreement :
    ∀ᶠ j : ℕ in atTop, ∀ b : ℝ,
      weak S.delay S.weight (j-1) b = strict S.delay S.weight (j-1) b := by
  filter_upwards [S.eventual_singleton] with j h b
  have z := (h b).countable.measure_zero volume
  have e : ∀ᵐ v ∂volume, ¬ (S.weight (j-1) v = b ∧ portion S.delay (j-1) v ≠ 0) := by
    rw [ae_iff]
    simpa only [not_not] using z
  rw [S.layers.weak_gap]
  apply add_eq_left.mpr
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae e] with v hv
  by_cases u : S.weight (j-1) v = b
  · rw [if_pos u]
    exact by_contra fun x => hv ⟨u,x⟩
  rw [if_neg u,Pi.zero_apply]

end Sweep

end Shape
end Chirp
#print axioms Chirp.Shape.Sweep.initial_decrease
#print axioms Chirp.Shape.Sweep.eventual_singleton
#print axioms Chirp.Shape.Sweep.eventual_agreement
