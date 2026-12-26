import SweepGrid

open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Rect
open Expansion
open scoped Classical

/-- The indices are the original frequency and time cells before trimming. -/
abbrev Tile := Σ _ : Seg, Seg

def indices (α w : ℝ) (r : Tile) := labels w (center α r.1) r.2.mid

namespace Plan
variable {α η : ℝ} {k : ℕ} (P : Plan α k) {J I : Seg} {v y w : ℝ} {a : ℤ}

def tiles : Finset Tile := P.F.sigma P.cells
def box (r : Tile) := (P.part r.1).pts ×ˢ (P.base r.2).pts
def area (r : Tile) := (P.part r.1).len * (P.base r.2).len

lemma tile_mem {r : Tile} (hr : r ∈ P.tiles) : r.1 ∈ P.F ∧ r.2 ∈ P.cells r.1 :=
  Finset.mem_sigma.mp hr

lemma base_fits (hj : J ∈ P.F) (hi : I ∈ P.cells J) : (P.base I).fits 0 1 := by
  obtain ⟨l,m,r⟩ := time_fits hi P.hp
  exact ⟨l,m,r.trans (P.speed hj (P.mid hj)).2.1⟩

lemma disjoint_parts : splitOn P.F P.part := by
  intro i hi j hj ne
  have h : i.apart j := P.split i hi j hj ne
  have hp := P.dp
  simp only [part,Seg.apart,Seg.trim]
  rcases h with e|e
  · left; linarith
  · right; linarith

lemma same_tile {r s : Tile} (h : r.1 = s.1) (e : r.2 = s.2) : r = s :=
  Sigma.ext h (heq_of_eq e)

theorem boxes_disjoint {r s : Tile} (hr : r ∈ P.tiles) (hs : s ∈ P.tiles) (ne : r ≠ s) :
    Disjoint (P.box r) (P.box s) := by
  obtain ⟨j,i⟩ := P.tile_mem hr
  obtain ⟨l,k⟩ := P.tile_mem hs
  apply Set.disjoint_left.mpr
  intro x hx hy
  by_cases h : r.1 = s.1
  · rw [← h] at k
    have dis := time_split _ _ P.hp r.2 i s.2 k (fun e => ne (same_tile h e))
    exact Set.disjoint_left.mp dis.disjoint hx.2 hy.2
  exact Set.disjoint_left.mp (P.disjoint_parts _ j _ l h).disjoint hx.1 hy.1

theorem stable (hj : J ∈ P.F) (hi : I ∈ P.cells J)
    (hv : v ∈ (P.part J).pts) (hy : y ∈ (P.base I).pts) :
    y ∈ Ioo 0 (speedAt α v) ∧
    ∀ w, edge w → labels w (speedAt α v) y = labels w (center α J) I.mid := by
  have m := P.part_mem hv
  obtain ⟨p,r,_,b⟩ := P.speed hj m
  obtain ⟨e,f,_,g⟩ := P.speed hj (P.mid hj)
  have d := P.drift hj m
  have t := time_margins hi hy
  refine ⟨⟨P.hp.trans_le t.1,by linarith [(abs_lt.mp d).1,t.2]⟩,
    fun w hw => stable_labels hw P.hp e f g p r b d ?_ hi hy⟩
  intro a ha
  exact (P.movement hj m ha).trans (by linarith [P.hp])

theorem rectangle {r : Tile} (hr : r ∈ P.tiles) (h : (v,y) ∈ P.box r) :
    v ∈ Ioo (0:ℝ) 1 ∧ y ∈ Ioo 0 (speedAt α v) ∧
      labels 0 (speedAt α v) y = indices α 0 r ∧ labels (-1) (speedAt α v) y = indices α (-1) r := by
  obtain ⟨j,i⟩ := P.tile_mem hr
  obtain ⟨b,t⟩ := P.stable j i h.1 h.2
  have a := P.outer j
  have m := P.part_mem h.1
  exact ⟨⟨P.G.active.lo.trans_le (a.1.trans m.1),m.2.trans_lt a.2.2.1⟩,b,
    t 0 (.inl rfl),t (-1) (.inr rfl)⟩

/-- The same finite label box also handles the extra output tests at a+1 and a-k. -/
theorem label_guards {r : Tile} (hr : r ∈ P.tiles) (hw : edge w)
    (ha : a ∈ indices α w r) :
    a ∈ P.allowed ∧ a+1 ∈ P.allowed ∧ a-(k:ℤ) ∈ P.allowed := by
  obtain ⟨j,i⟩ := P.tile_mem hr
  obtain ⟨p,u,b,_⟩ := P.speed j (P.mid j)
  have l := label_bound hw p u (Seg.inside (time_fits i P.hp) (time_mid i P.hp)) b ha
  simp only [allowed,S,Finset.mem_Icc]
  omega

def band (J : Seg) (hj : J ∈ P.F) := (P.realize hj).choose

lemma spec (hj : J ∈ P.F) : P.Realizes J (P.band J hj) := (P.realize hj).choose_spec

def group (r : P.tiles) (a : ℤ) (ha : a ∈ P.allowed) : GroupData (reflectedPhase α) :=
  let hj := (P.tile_mem r.property).1
  ⟨P.band r.val.1 hj,a,(P.spec hj).guards a ha,(P.base r.val.2).pts⟩

lemma group_window (r : P.tiles) (ha : a ∈ P.allowed) (z : ℝ) :
    z ∈ (P.group r a ha).window ↔
      ∃ y ∈ (P.base r.val.2).pts, |z-(y+a*center α r.val.1)| < P.h/2 := by
  have e := P.spec (P.tile_mem r.property).1
  simp only [GroupData.window,group,mem_setOf_eq,e.margin,e.velocity]

theorem window_membership (r : P.tiles) (ha : a ∈ P.allowed)
    {z : ℝ} (hz : z ∈ (P.group r a ha).window) (hw : edge w) :
    z ∈ Ico w (w+2) ↔ a ∈ indices α w r.val := by
  obtain ⟨y,hy,h⟩ := (P.group_window r ha z).mp hz
  obtain ⟨j,i⟩ := P.tile_mem r.property
  exact window_test i P.hp (P.speed j (P.mid j)).1 ha hw hy (h.trans (by linarith [P.hp]))

/-- Separation in the exact sense required by GroupData.cross_bound. -/
theorem separated (r s : P.tiles) {b : ℤ} (ha : a ∈ P.allowed) (hb : b ∈ P.allowed)
    (ne : r ≠ s ∨ a ≠ b) : (P.group r a ha).separated (P.group s b hb) := by
  obtain ⟨j,i⟩ := P.tile_mem r.property
  obtain ⟨l,t⟩ := P.tile_mem s.property
  by_cases h : r.val.1 = s.val.1
  · left
    apply Set.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x,hx,e⟩ := (P.group_window r ha z).mp hz
    obtain ⟨y,hy,f⟩ := (P.group_window s hb z).mp hz'
    rw [← h] at t f
    have d : r.val.2 ≠ s.val.2 ∨ a ≠ b :=
      ne.imp_left fun he g => he (Subtype.ext (same_tile h g))
    have u := time_separation i t hx hy d (P.speed j (P.mid j)).1 P.hp
    obtain ⟨e₁,e₂⟩ := abs_lt.mp e
    obtain ⟨f₁,f₂⟩ := abs_lt.mp f
    rw [lt_abs] at u
    rcases u with u|u <;> linarith
  right
  have u := P.spec j
  have v := P.spec l
  simp only [group,u.left,u.right,v.left,v.right]
  apply Set.disjoint_left.mpr
  intro x hx hy
  have dis : r.val.1.apart s.val.1 := P.split _ j _ l h
  rcases dis with d|d <;> linarith [hx.1,hx.2,hy.1,hy.2]


end Plan

end Rect
end Chirp
#print axioms Chirp.Rect.Plan.boxes_disjoint
#print axioms Chirp.Rect.Plan.stable
#print axioms Chirp.Rect.Plan.rectangle
#print axioms Chirp.Rect.Plan.label_guards
#print axioms Chirp.Rect.Plan.window_membership
#print axioms Chirp.Rect.Plan.separated
