import PathEntries

open MeasureTheory Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
open Expansion

variable {α l u v : ℝ} {k : ℕ} {c : ℝ → ℂ}

/-- A nonzero return moves by strictly less than one window half-width. -/
theorem return_distance (R : ReturnBand α k c l u) (nz : c v ≠ 0) :
    k * speedAt α v < 1 := by
  by_cases e : k = 0
  · simp [e]
  have hv : v ∈ Icc l u := by_contra fun z => nz (R.supp _ z)
  have b := R.active e
  rw [speedAt,if_pos (hv.2.trans_lt b.1),← mul_div_assoc,div_lt_one R.pos]
  exact (mul_le_mul_of_nonneg_left hv.2 (Nat.cast_nonneg k)).trans_lt b.2

namespace Plan
variable (P : Plan α k) {H : ℕ}

lemma positions (h : P.Ready H) (s : P.Slot H)
    (i : P.labelsAt H (-1) s) (a : P.labelsAt H 0 s) :
    let y := s.1.val.2.mid
    let q := speedAt α (P.frequency H s)
    0 < q ∧ 0 ≤ y+a.val*q ∧ y+i.val*q < 1 ∧
      (a.val ∉ P.labelsAt H (-1) s → 1 ≤ y+a.val*q) ∧
      (i.val ∉ P.labelsAt H 0 s → y+i.val*q < 0) := by
  intro y q
  obtain ⟨_,hq,_,e,f⟩ := P.slot_labels h s
  have ia := (mem_labels (w := 0) (y := y) (a := a.val) hq).mp (e.symm ▸ a.property)
  have oi := (mem_labels (w := -1) (y := y) (a := i.val) hq).mp (f.symm ▸ i.property)
  have iz : y+i.val*q < 1 := by linarith [oi.2]
  refine ⟨hq,ia.1,iz,?_,?_⟩
  · intro n
    by_contra! g
    apply n
    rw [← f,mem_labels hq]
    exact ⟨by linarith [ia.1],by linarith⟩
  intro n
  by_contra! g
  apply n
  rw [← e,mem_labels hq]
  exact ⟨g,by linarith⟩

/-- The only possible coupling involving an exterior row OR column is
the backward step. This formula keeps both directions of coupling. -/
theorem exterior_entry (h : P.Ready H) (s : P.Slot H)
    (i : P.labelsAt H (-1) s) (a : P.labelsAt H 0 s)
    (ext : a.val ∉ P.labelsAt H (-1) s ∨ i.val ∉ P.labelsAt H 0 s) (c : ℝ → ℂ) :
    P.path H c s (axis a) i =
      if i.val = a.val-k then scaled H k c (P.frequency H s) else 0 := by
  obtain ⟨hq,lo,hi,ex,ey⟩ := P.positions h s i a
  have lt : i.val < a.val := by
    by_contra! z
    have m := mul_le_mul_of_nonneg_right (show (a.val:ℝ) ≤ i.val by exact_mod_cast z) hq.le
    rcases ext with n|n
    · linarith [ex n]
    · linarith [ey n]
  rw [path,path_entry,if_neg (by omega : i.val ≠ a.val+1),if_neg lt.ne,zero_add,zero_add]

/-- In the sharp model the exterior rows and columns vanish exactly. -/
theorem sharp_exterior (h : P.Ready H) (s : P.Slot H)
    (i : P.labelsAt H (-1) s) (a : P.labelsAt H 0 s)
    (ext : a.val ∉ P.labelsAt H (-1) s ∨ i.val ∉ P.labelsAt H 0 s) :
    P.path H (fun _ => 0) s (axis a) i = 0 := by
  rw [P.exterior_entry h s i a ext]
  simp [scaled]

/-- An exterior input can feed the common block and conversely.
The corner from an exterior input directly to an exterior output is zero. -/
theorem exterior_corner (R : ReturnBand α k c l u) (h : P.Ready H) (s : P.Slot H)
    (i : P.labelsAt H (-1) s) (a : P.labelsAt H 0 s)
    (ha : a.val ∉ P.labelsAt H (-1) s) (hi : i.val ∉ P.labelsAt H 0 s) :
    P.path H c s (axis a) i = 0 := by
  rw [P.exterior_entry h s i a (.inl ha)]
  by_cases nz : c (P.frequency H s) = 0
  · simp [scaled,nz]
  apply if_neg
  intro e
  obtain ⟨_,_,_,ex,ey⟩ := P.positions h s i a
  have g := ey hi
  rw [e,Int.cast_sub,Int.cast_natCast] at g
  linarith [ex ha,return_distance R nz]

end Plan

end Rect
end Chirp
#print axioms Chirp.Rect.return_distance
#print axioms Chirp.Rect.Plan.exterior_entry
#print axioms Chirp.Rect.Plan.sharp_exterior
#print axioms Chirp.Rect.Plan.exterior_corner
