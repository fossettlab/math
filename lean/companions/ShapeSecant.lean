import ShapeChart

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Shape

variable {j : ℕ} {x : ℝ}

lemma zero_mem : (0:ℝ) ∈ Ioo (-1:ℝ) 1 := by norm_num

theorem point_bound (hj : 2 ≤ j) (hx : x ∈ Ioo (-1:ℝ) 1) :
    0 < (j:ℝ)*point j x ∧ (j:ℝ)*point j x ≤ 2 := by
  have p := point_mem hj hx
  exact ⟨mul_pos (by exact_mod_cast (by omega : 0 < j)) p.1,
    by nlinarith [point_mul hj hx,p.1,p.2,hx.2]⟩

theorem point_small {r : ℝ} (hr : 0 < r) :
    ∀ᶠ j : ℕ in atTop, ∀ x ∈ Ioo (-1:ℝ) 1, point j x < r := by
  filter_upwards [eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2/r))] with j hj h x hx
  have a : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  exact (mul_lt_mul_iff_right₀ a).mp ((point_bound hj hx).2.trans_lt ((div_lt_iff₀ hr).mp h))

theorem point_limit (hx : x ∈ Ioo (-1:ℝ) 1) :
    Tendsto (fun j => point j x) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    filter_upwards [eventually_ge_atTop 2] with j hj
    exact hb.trans (point_mem hj hx).1
  intro b hb
  filter_upwards [point_small hb] with j h
  exact h x hx

theorem scaled_point_limit (hx : x ∈ Ioo (-1:ℝ) 1) :
    Tendsto (fun j : ℕ => (j:ℝ)*point j x) atTop (𝓝 1) := by
  have r := ((point_limit hx).const_mul x).add_const 1
  rw [mul_zero,zero_add] at r
  apply r.congr'
  filter_upwards [eventually_ge_atTop 2] with j hj
  linarith [point_mul hj hx]

/-- A secant extended by the derivative on the diagonal. -/
def secant (f : ℝ → ℝ) (a b : ℝ) :=
  if a = b then deriv f a else (f b - f a)/(b-a)

lemma secant_mul (f : ℝ → ℝ) (a b : ℝ) :
    secant f a b * (b-a) = f b - f a := by
  unfold secant
  split
  · subst b; simp
  · exact div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm ‹a ≠ b›))

lemma secant_mean {f : ℝ → ℝ} {a b : ℝ}
    (h : ∀ t ∈ uIcc a b, DifferentiableAt ℝ f t) :
    ∃ c ∈ uIcc a b, secant f a b = deriv f c := by
  rcases lt_trichotomy a b with l|l|l
  · rw [uIcc_of_le l.le] at h ⊢
    obtain ⟨c,hc,e⟩ := exists_deriv_eq_slope f l
      (fun t ht => (h t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h t (Ioo_subset_Icc_self ht)).differentiableWithinAt)
    exact ⟨c,Ioo_subset_Icc_self hc,by rw [secant,if_neg l.ne,e]⟩
  · subst b
    exact ⟨a,left_mem_uIcc,by simp [secant]⟩
  rw [uIcc_of_ge l.le] at h ⊢
  obtain ⟨c,hc,e⟩ := exists_deriv_eq_slope f l
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h t (Ioo_subset_Icc_self ht)).differentiableWithinAt)
  exact ⟨c,Ioo_subset_Icc_self hc,by rw [secant,if_neg l.ne',e,← neg_sub (f b),← neg_sub b,
    neg_div_neg_eq]⟩

theorem secant_limit {f : ℝ → ℝ} (hf : ContDiffAt ℝ 1 f 0)
    {a b : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun j => secant f (a j) (b j)) atTop (𝓝 (deriv f 0)) := by
  apply tendsto_def.mpr
  intro D hD
  have c : ContinuousAt (deriv f) 0 := (hf.derivWithin (m := 0) (by norm_num)).continuousAt
  have r : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ f t ∧ deriv f t ∈ D :=
    ((hf.eventually (by simp)).mono fun _ h => h.differentiableAt one_ne_zero).and (c hD)
  have e : ∀ᶠ s in (𝓝 (0:ℝ)).smallSets,
      ∀ t ∈ s, DifferentiableAt ℝ f t ∧ deriv f t ∈ D :=
    eventually_smallSets.mpr ⟨_,r,fun _ h _ ht => h ht⟩
  filter_upwards [(ha.uIcc hb).eventually e] with j hj
  obtain ⟨t,ht,eq⟩ := secant_mean (fun u h => (hj u h).1)
  exact show secant f (a j) (b j) ∈ D from eq.symm ▸ (hj t ht).2

end Shape
end Chirp
#print axioms Chirp.Shape.point_bound
#print axioms Chirp.Shape.point_small
#print axioms Chirp.Shape.point_limit
#print axioms Chirp.Shape.scaled_point_limit
#print axioms Chirp.Shape.secant_limit
