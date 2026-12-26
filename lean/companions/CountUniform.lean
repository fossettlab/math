import CountCritical

open Module MeasureTheory Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Counts
open Forecast Rect Expansion Paths

variable {α b : ℝ}

lemma scale_anti (α κ : ℝ) (H : ℕ) :
    Antitone (fun c => normalized α H (scale κ c H)) :=
  fun _ _ h => normalized_anti α H (mul_le_mul_of_nonneg_right h (by positivity))

/-- The strict count is stable when the rescaled threshold itself converges
to a positive limit. No rate or prescribed side of approach is needed. -/
theorem moving_count (ha : 0 < α) (ht : α < 1) (k : ℕ) (hb : 0 < b)
    {ι : Type*} {l : Filter ι} {h : ι → ℕ} {c : ι → ℝ}
    (hh : Tendsto h l atTop) (hc : Tendsto c l (𝓝 b)) :
    Tendsto (fun i => normalized α (h i) (scale (half (k+1)) (c i) (h i)))
      l (𝓝 (curve α k b)) := by
  obtain ⟨right,left⟩ := curve_sides α k b
  rw [collapse α k hb] at left
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨d,hd,t⟩ := ((show ∀ᶠ d : ℝ in 𝓝[>] b, b < d from self_mem_nhdsWithin).and
      (right.eventually (lt_mem_nhds hx))).exists
    filter_upwards [((critical_count ha ht k (hb.trans hd)).comp hh).eventually
      (lt_mem_nhds t),hc.eventually (gt_mem_nhds hd)] with i p q
    exact p.trans_le (scale_anti α _ (h i) q.le)
  intro x hx
  have pos : ∀ᶠ a : ℝ in 𝓝[<] b, 0 < a := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hb)
  obtain ⟨a,hp,hl,t⟩ := (pos.and ((show ∀ᶠ a : ℝ in 𝓝[<] b, a < b from
    self_mem_nhdsWithin).and (left.eventually (gt_mem_nhds hx)))).exists
  filter_upwards [((critical_count ha ht k hp).comp hh).eventually
    (gt_mem_nhds t),hc.eventually (lt_mem_nhds hl)] with i p q
  exact (scale_anti α _ (h i) q.le).trans_lt p

/-- Uniformity in b on compact subsets of the positive half-line, for
fixed α and j. The finite counts may have jumps on these very sets. -/
theorem uniform_count (ha : 0 < α) (ht : α < 1) (k : ℕ)
    {S : Set ℝ} (hs : IsCompact S) (hp : S ⊆ Ioi 0) :
    TendstoUniformlyOn (fun H b => normalized α H (scale (half (k+1)) b H))
      (curve α k) atTop S := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hs,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro b h
  have t : Tendsto (@Prod.snd ℕ ℝ) (atTop ×ˢ 𝓝[S] b) (𝓝 b) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have a := (curve_continuous α k (hp h)).tendsto.comp t
  have d := moving_count ha ht k (hp h) tendsto_fst t
  exact (tendsto_right_nhds_uniformity.comp a).uniformity_trans
    (tendsto_left_nhds_uniformity.comp d)

end Counts
end Chirp
#print axioms Chirp.Counts.moving_count
#print axioms Chirp.Counts.uniform_count
