import GridCount

open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Rect
open Expansion
open scoped Classical

namespace Plan
variable {α η : ℝ} {k : ℕ} (P : Plan α k) {J I : Seg} {v y w : ℝ} {a : ℤ}

def L (H : ℕ) (r : Tile) := (P.base r.2).count H
def nodes (H : ℕ) (r : Tile) := (P.part r.1).carriers (P.L H r)
def Ready (H : ℕ) := 0 < H ∧ ∀ r ∈ P.tiles, 0 < P.L H r

theorem ready : ∀ᶠ H in atTop, P.Ready H := by
  have b : ∀ᶠ H in atTop, ∀ r ∈ P.tiles, 0 < P.L H r := by
    rw [Finset.eventually_all]
    intro r hr
    obtain ⟨j,i⟩ := P.tile_mem hr
    exact (Seg.count_grows (P.base_fits j i)).eventually (eventually_gt_atTop 0)
  exact (eventually_gt_atTop 0).and b

variable {H : ℕ}

/-- Actual samples. Every allowed translate of the same tile uses the
same consecutive time sites and exactly the same set of carriers. -/
def sample (h : P.Ready H) (r : P.tiles) (a : ℤ) (ha : a ∈ P.allowed) :
    (P.group r a ha).Sample (H:ℝ) := by
  have j := (P.tile_mem r.property).1
  have i := (P.tile_mem r.property).2
  have f := P.base_fits j i
  letI nz : NeZero (P.L H r.val) := ⟨(h.2 _ r.property).ne'⟩
  refine ⟨P.L H r.val,nz,by exact_mod_cast Seg.count_le f H,
    ((P.base r.val.2).first H : ℤ),fun s hs => (Seg.sites f h.1 s).mp hs,
    P.nodes H r.val,?_⟩
  intro z
  exact (P.spec j).nodes z.val ((Seg.carrier_mem (P.part_fits j) z.val).mp z.property)

theorem sample_size (h : P.Ready H) (r : P.tiles) (ha : a ∈ P.allowed) :
    Module.finrank ℂ (Amplitudes (P.sample h r a ha).J) = (P.nodes H r.val).card := by
  change Module.finrank ℂ (EuclideanSpace ℂ (P.nodes H r.val)) = _
  rw [finrank_euclideanSpace,Fintype.card_coe]

theorem node_error {r : Tile} (hr : r ∈ P.tiles) (H : ℕ) :
    |((P.nodes H r).card:ℝ) - H*P.area r| < 2 := by
  obtain ⟨j,i⟩ := P.tile_mem hr
  have f := P.part_fits j
  have b := P.base_fits j i
  have t : |(P.L H r:ℝ) - H*(P.base r.2).len| < 1 := Seg.count_error b H
  have s := Seg.count_error f (P.L H r)
  have u : (P.part r.1).len ≤ 1 := by unfold Seg.len; linarith [f.1,f.2.2]
  have e := mul_lt_mul_of_pos_right t (Seg.length f)
  rw [nodes,Seg.carrier_count f,area]
  let A := ((P.part r.1).count (P.L H r):ℝ)
  calc
    _ = |(A - P.L H r*(P.part r.1).len) +
        ((P.L H r:ℝ) - H*(P.base r.2).len)*(P.part r.1).len| := by unfold A; congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ < 2 := by rw [abs_mul,abs_of_pos (Seg.length f)]; unfold A; linarith

/-- Total column count, counting every physical position on its own path. -/
def columns (w : ℝ) (H : ℕ) :=
  ∑ r ∈ P.tiles, (P.nodes H r).card * (indices α w r).card

def rounding (w : ℝ) := ∑ r ∈ P.tiles, (2:ℝ) * (indices α w r).card

theorem column_error (w : ℝ) (H : ℕ) :
    |(P.columns w H:ℝ) - H * P.mass w| ≤ P.rounding w := by
  unfold columns mass rounding
  rw [Nat.cast_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro r hr
  rw [Nat.cast_mul,← mul_assoc,← sub_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (indices α w r).card)]
  exact mul_le_mul_of_nonneg_right (P.node_error hr H).le (Nat.cast_nonneg _)

theorem column_limit (w : ℝ) :
    Tendsto (fun H : ℕ => (P.columns w H:ℝ)/H) atTop (𝓝 (P.mass w)) := by
  have u : Tendsto (fun n : ℕ => P.rounding w / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ u
  filter_upwards [eventually_gt_atTop 0] with N h
  have p : (0:ℝ) < N := by exact_mod_cast h
  rw [Real.norm_eq_abs,div_sub' p.ne',abs_div,abs_of_pos p]
  exact div_le_div_of_nonneg_right (P.column_error w N) p.le

/-- Strict spare capacity on both sides, with the *combined* omitted
dimension eventually below η H. H is chosen only after the guards. -/
theorem capacity (good : P.Good η) :
    ∀ᶠ H : ℕ in atTop, P.Ready H ∧ P.columns 0 H < 2*H ∧ P.columns (-1) H < 2*H ∧
      (2*(H:ℝ)-P.columns 0 H)+(2*(H:ℝ)-P.columns (-1) H) < η*H := by
  have u := P.column_limit 0
  have t := P.column_limit (-1)
  have l : P.mass 0 < 2 := sub_pos.mp (P.deficit good (.inl rfl)).1
  have r : P.mass (-1) < 2 := sub_pos.mp (P.deficit good (.inr rfl)).1
  have b : 4-η < P.mass 0+P.mass (-1) := by linarith [P.omitted_eq,P.coverage good]
  filter_upwards [P.ready,u.eventually (gt_mem_nhds l),t.eventually (gt_mem_nhds r),
    (u.add t).eventually (lt_mem_nhds b)] with H h i j d
  have p : (0:ℝ) < H := by exact_mod_cast h.1
  rw [← add_div,lt_div_iff₀ p] at d
  exact ⟨h,by exact_mod_cast (div_lt_iff₀ p).mp i,by exact_mod_cast (div_lt_iff₀ p).mp j,
    by linarith⟩

end Plan

end Rect
end Chirp
#print axioms Chirp.Rect.Plan.ready
#print axioms Chirp.Rect.Plan.sample_size
#print axioms Chirp.Rect.Plan.node_error
#print axioms Chirp.Rect.Plan.column_error
#print axioms Chirp.Rect.Plan.column_limit
#print axioms Chirp.Rect.Plan.capacity
