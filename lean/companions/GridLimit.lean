import PacketGrid

open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Rect
open Expansion
open scoped Classical

namespace Seg

/-- The bounded, almost everywhere continuous formulation of the Riemann
test. Bounds apply at every node, including any sampled discontinuities. -/
structure Test (I : Seg) (f : ℝ → ℝ) : Prop where
  bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ I.pts, ‖f x‖ ≤ B
  regular : ∀ᵐ x ∂volume.restrict I.pts, ContinuousWithinAt f I.pts x

variable {I : Seg} {f : ℝ → ℝ} {N i : ℕ}

lemma Test.extend (t : I.Test f) :
    ∀ᵐ x ∂volume, ContinuousAt (I.pts.indicator f) x := by
  have e (a : ℝ) : ∀ᵐ x ∂volume, x ≠ a := by
    rw [ae_iff]
    simp
  have h := (ae_restrict_iff' (show MeasurableSet I.pts from measurableSet_Ico)).mp t.regular
  filter_upwards [h,e I.lo,e I.hi] with x hx l r
  by_cases m : x ∈ I.pts
  · have nb : I.pts ∈ 𝓝 x :=
      mem_of_superset (Ioo_mem_nhds (m.1.lt_of_ne (Ne.symm l)) m.2) Ioo_subset_Ico_self
    apply ((hx m).continuousAt nb).congr
    filter_upwards [nb] with z hz
    exact (indicator_of_mem hz f).symm
  have out : x ∉ Icc I.lo I.hi :=
    fun h => m ⟨h.1,h.2.lt_of_ne r⟩
  apply (continuousAt_const (y := (0:ℝ))).congr
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds out] with y hy
  exact (indicator_of_notMem (show y ∉ I.pts from fun e => hy (Ico_subset_Icc_self e)) f).symm

def bin (N i : ℕ) : Seg := ⟨(i:ℝ)/N,((i:ℝ)+1)/N⟩

def stair (I : Seg) (N : ℕ) (f : ℝ → ℝ) :=
  paint (I.grid N) (bin N) (fun i => f ((i:ℝ)/N))

lemma bin_fits (h : i < N) : (bin N i).fits 0 1 := by
  have p : (0:ℝ) < N := by exact_mod_cast (Nat.zero_le i).trans_lt h
  exact ⟨by simp only [bin]; positivity,div_lt_div_of_pos_right (by simp) p,
    (div_le_one p).mpr (by exact_mod_cast (show i+1 ≤ N from h))⟩

lemma bins_split (I : Seg) (N : ℕ) : splitOn (I.grid N) (bin N) := by
  have s (i j : ℕ) (a : i < j) : (bin N i).hi ≤ (bin N j).lo :=
    div_le_div_of_nonneg_right (by exact_mod_cast (show i+1 ≤ j from a)) (Nat.cast_nonneg N)
  intro i _ j _ h
  rcases lt_or_gt_of_ne h with e|e
  · exact .inl (s _ _ e)
  · exact .inr (s _ _ e)

lemma stair_value (h : 0 < N) {x : ℝ} (hx : 0 ≤ x) (I : Seg) (f : ℝ → ℝ) :
    I.stair N f x = I.pts.indicator f (⌊x*N⌋₊/ (N:ℝ)) := by
  have p : (0:ℝ) < N := by exact_mod_cast h
  have e (i : ℕ) : x ∈ (bin N i).pts ↔ ⌊x*N⌋₊ = i := by
    rw [pts,bin,mem_Ico,div_le_iff₀ p,lt_div_iff₀ p,Nat.floor_eq_iff (by positivity)]
  by_cases m : ⌊x*N⌋₊ ∈ I.grid N
  · rw [stair,paint_on (bins_split I N) m ((e _).mpr rfl),indicator_of_mem ((grid_mem h).mp m)]
  rw [indicator_of_notMem (mt (grid_mem h).mpr m)]
  exact paint_off (fun i hi u => m ((e i).mp u ▸ hi)) _

lemma stair_integral (b : I.fits 0 1) (N : ℕ) (f : ℝ → ℝ) :
    IntegrableOn (I.stair N f) (Ico 0 1) ∧
      (∫ x in Ico (0:ℝ) 1, I.stair N f x) = (∑ i ∈ I.grid N, f ((i:ℝ)/N)) / N := by
  have fits (i) (hi : i ∈ I.grid N) := bin_fits (grid_lt b hi)
  obtain ⟨u,w⟩ := paint_integral fits (fun i => f ((i:ℝ)/N))
  refine ⟨u,w.trans ?_⟩
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by simp only [len,bin]; ring

theorem riemann (b : I.fits 0 1) (t : I.Test f) :
    Tendsto (fun N : ℕ => (∑ i ∈ I.grid N, f ((i:ℝ)/N)) / N) atTop
      (𝓝 (∫ x in I.pts, f x)) := by
  obtain ⟨B,hb,h⟩ := t.bounded
  have bd (N : ℕ) : ∀ᵐ x ∂volume.restrict (Ico (0:ℝ) 1), ‖I.stair N f x‖ ≤ B := by
    filter_upwards with x
    by_cases m : ∃ i ∈ I.grid N, x ∈ (bin N i).pts
    · obtain ⟨i,hi,hx⟩ := m
      rw [stair,paint_on (bins_split I N) hi hx]
      exact h _ ((grid_mem ((Nat.zero_le _).trans_lt (grid_lt b hi))).mp hi)
    push Not at m
    rw [stair,paint_off m,norm_zero]
    exact hb
  have lim : ∀ᵐ x ∂volume.restrict (Ico (0:ℝ) 1),
      Tendsto (fun N => I.stair N f x) atTop (𝓝 (I.pts.indicator f x)) := by
    apply (ae_restrict_iff' measurableSet_Ico).mpr
    filter_upwards [t.extend] with x hx t
    apply (hx.tendsto.comp ((tendsto_nat_floor_mul_div_atTop t.1).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))).congr'
    filter_upwards [eventually_gt_atTop 0] with N hn
    exact (stair_value hn t.1 I f).symm
  have d := tendsto_integral_of_dominated_convergence _ (fun N =>
    (stair_integral b N f).1.aestronglyMeasurable) (const_int _ _ B) bd lim
  rw [setIntegral_indicator (show MeasurableSet I.pts from measurableSet_Ico),
    inter_eq_self_of_subset_right (inside b)] at d
  exact d.congr' (Eventually.of_forall fun N => (stair_integral b N f).2)

end Seg

namespace Plan
variable {α η : ℝ} {k : ℕ} (P : Plan α k) {J I : Seg} {v y w : ℝ} {a : ℤ}

/-- The exact ZMod carriers of the packet, normalized by the horizon H.
The limiting measure is the frequency integral times the base length. -/
theorem density {r : Tile} (hr : r ∈ P.tiles) {f : ℝ → ℝ} (t : (P.part r.1).Test f) :
    Tendsto (fun H : ℕ =>
      (∑ j ∈ P.nodes H r, f ((j.val:ℝ)/P.L H r)) / H) atTop
      (𝓝 ((P.base r.2).len * ∫ v in (P.part r.1).pts, f v)) := by
  obtain ⟨j,i⟩ := P.tile_mem hr
  have b := P.base_fits j i
  have k := P.part_fits j
  have g := Seg.count_grows b
  apply ((Seg.count_limit b).mul ((Seg.riemann k t).comp g)).congr'
  filter_upwards [g.eventually (eventually_gt_atTop 0)] with H h
  have p : (P.L H r:ℝ) ≠ 0 := by exact_mod_cast h.ne'
  change (P.L H r:ℝ)/H * ((∑ a ∈ (P.part r.1).grid (P.L H r), f ((a:ℝ)/P.L H r)) /
    (P.L H r:ℝ)) = _
  rw [nodes,Seg.carriers,Finset.sum_image (Seg.grid_inj k _)]
  have eq : ∀ a ∈ (P.part r.1).grid (P.L H r),
      f (((a : ZMod (P.L H r)).val:ℝ)/P.L H r) = f ((a:ℝ)/P.L H r) := by
    intro a ha
    rw [ZMod.val_natCast_of_lt (Seg.grid_lt k ha)]
  rw [Finset.sum_congr rfl eq]
  field_simp

end Plan

end Rect
end Chirp
#print axioms Chirp.Rect.Seg.riemann
#print axioms Chirp.Rect.Plan.density
