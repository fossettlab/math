import CountTests

open Module MeasureTheory Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Counts
open Forecast Rect Expansion Paths
variable {α b L η : ℝ} {k H : ℕ} (P : Plan α k) {g : ℝ → ℝ} {v y : ℝ} {r : Tile}

def tileDepth (α : ℝ) (r : Tile) :=
  lastIndex (indices α 0 r) (indices α (-1) r)

def tileScore (α : ℝ) (k : ℕ) (g : ℝ → ℝ) (r : Tile) (v : ℝ) :=
  score k (tileDepth α r) (g v)

/-- A rectangle contributes its path count on the product of its two trimmed cells. -/
def strip (g : ℝ → ℝ) (r : Tile) (v : ℝ) : ℝ → ℝ :=
  if v ∈ (P.part r.1).pts then
    (P.base r.2).pts.indicator (fun _ => tileScore α k g r v)
  else 0

def retained (g : ℝ → ℝ) (v y : ℝ) := ∑ r ∈ P.tiles, strip P g r v y

def retainedAt (g : ℝ → ℝ) (v : ℝ) :=
  ∑ r ∈ P.tiles, (P.part r.1).pts.indicator
    (fun x => (P.base r.2).len * tileScore α k g r x) v

def retainedMass (g : ℝ → ℝ) :=
  ∑ r ∈ P.tiles, (P.base r.2).len * ∫ v in (P.part r.1).pts, tileScore α k g r v

lemma strip_off (h : (v,y) ∉ P.box r) : strip P g r v y = 0 := by
  unfold strip
  split
  · rename_i hv
    exact indicator_of_notMem (fun hy => h ⟨hv,hy⟩) _
  rfl

theorem retained_eq (g : ℝ → ℝ) (v y : ℝ) :
    retained P g v y = if P.kept v y then score k (depth (speedAt α v) y) (g v) else 0 := by
  unfold retained
  split
  · rename_i h
    obtain ⟨r,hr,m⟩ := h
    obtain ⟨_,_,i,o⟩ := P.rectangle hr m
    rw [Finset.sum_eq_single_of_mem r hr,strip,if_pos m.1,indicator_of_mem m.2,
      depth,i,o]
    · rfl
    intro s hs ne
    exact strip_off P (fun t => Set.disjoint_left.mp (P.boxes_disjoint hs hr ne) t m)
  · rename_i h
    exact Finset.sum_eq_zero fun r hr => strip_off P (fun t => h ⟨r,hr,t⟩)

/-- On the omitted region a path can lose at most its input label count.
This estimate does not require bounded path lengths near v = 0. -/
theorem retained_bounds (u : Rule α k g L) (hv : v ∈ Ioo (0:ℝ) 1)
    (hy : y ∈ Ioo 0 (speedAt α v)) :
    retained P g v y ≤ score k (depth (speedAt α v) y) (g v) ∧
      score k (depth (speedAt α v) y) (g v) ≤ retained P g v y + P.dropped 0 v y := by
  obtain ⟨l,h⟩ := speed_domain P.parameters.1 P.parameters.2.1 hv
  rw [retained_eq,Plan.dropped]
  by_cases a : P.kept v y
  · simp [a]
  simpa only [if_neg a,zero_add] using row_bounds (hv.1.trans_le l) h hy k (u.unit v)

lemma part_inside (hr : r ∈ P.tiles) : (P.part r.1).pts ⊆ Ioo (0:ℝ) 1 :=
  fun _ h => (P.tile_geometry (r := ⟨r,hr⟩) h).1

end Counts
end Chirp
#print axioms Chirp.Counts.retained_eq
#print axioms Chirp.Counts.retained_bounds
