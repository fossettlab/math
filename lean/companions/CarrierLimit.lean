import GridLimit
import Transition

open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Rect
open Expansion
open scoped Classical

/-- The discontinuous test in the chirp transition, with j = n+1. -/
def contributes (α : ℝ) (n : ℕ) (b v : ℝ) := b * Chirp.wave n v < peak α n

theorem threshold_test {α b : ℝ} {J : Seg} (hj : J.pts ⊆ Ioo (0:ℝ) 1)
    (n : ℕ) (hb : 0 < b) :
    J.Test (fun v => if contributes α n b v then 1 else 0) := by
  refine ⟨⟨1,zero_le_one,fun x _ => by split <;> simp⟩,?_⟩
  apply (ae_restrict_iff' (show MeasurableSet J.pts from measurableSet_Ico)).mpr
  have h := (ae_restrict_iff' measurableSet_Ioo).mp (no_ties α n hb)
  have u : Continuous (fun v => b * Chirp.wave n v) := by unfold Chirp.wave; fun_prop
  filter_upwards [h] with x hx mx
  apply ContinuousAt.continuousWithinAt
  rcases (hx (hj mx)).lt_or_gt with l|r
  · apply (continuousAt_const (y := (1:ℝ))).congr
    filter_upwards [u.continuousAt.eventually (gt_mem_nhds l)] with z hz
    exact (if_pos (show contributes α n b z from hz)).symm
  · apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [u.continuousAt.eventually (lt_mem_nhds r)] with z hz
    exact (if_neg (show ¬contributes α n b z from (not_lt_of_gt hz))).symm

namespace Plan
variable {α η : ℝ} {k : ℕ} (P : Plan α k) {J I : Seg} {v y w : ℝ} {a : ℤ}

/-- Finite sums may use different tests and multiplicities on different paths. -/
theorem density_sum {T : Finset Tile} (sub : T ⊆ P.tiles)
    (f : Tile → ℝ → ℝ) (test : ∀ r ∈ T, (P.part r.1).Test (f r)) :
    Tendsto (fun H : ℕ =>
      (∑ r ∈ T, ∑ j ∈ P.nodes H r, f r ((j.val:ℝ)/P.L H r)) / H) atTop
      (𝓝 (∑ r ∈ T, (P.base r.2).len * ∫ v in (P.part r.1).pts, f r v)) := by
  simp_rw [Finset.sum_div]
  refine tendsto_finsetSum T fun r hr => ?_
  simpa only [Finset.sum_div] using P.density (sub hr) (test r hr)

/-- In particular, count the actual carriers passing the strict test,
without assuming that no grid point lies on a tie. Take T to be the
tiles with the desired common path length. -/
theorem threshold_density {T : Finset Tile} (sub : T ⊆ P.tiles) (n : ℕ)
    {b : ℝ} (hb : 0 < b) :
    Tendsto (fun H : ℕ =>
      (↑(∑ r ∈ T, ((P.nodes H r).filter
        (fun j => contributes α n b ((j.val:ℝ)/P.L H r))).card) : ℝ) / H) atTop
      (𝓝 (∑ r ∈ T, (P.base r.2).len * ∫ v in (P.part r.1).pts,
        if contributes α n b v then (1:ℝ) else 0)) := by
  have h (r) (hr : r ∈ T) : (P.part r.1).pts ⊆ Ioo (0:ℝ) 1 := by
    intro v hv
    have t := P.outer (P.tile_mem (sub hr)).1
    have u := P.part_mem hv
    exact ⟨P.G.active.lo.trans_le (t.1.trans u.1),u.2.trans_lt t.2.2.1⟩
  have lim := P.density_sum sub (fun _ v => if contributes α n b v then 1 else 0)
    (fun r hr => threshold_test (h r hr) n hb)
  simpa only [Finset.sum_boole,Nat.cast_sum] using lim

end Plan

end Rect
end Chirp
#print axioms Chirp.Rect.Plan.density_sum
#print axioms Chirp.Rect.Plan.threshold_density
#print axioms Chirp.Rect.threshold_test
