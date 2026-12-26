import QuadraticCut

open MeasureTheory Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
open Expansion

variable {I O : Finset ℤ}

def axis (a : I) : Coeff I := WithLp.toLp 2 fun t => if t = a then 1 else 0

lemma step_entry (i : O) (a : I) (s : ℤ) :
    stepMap I O s (axis a) i = if i.val = a.val+s then (1:ℂ) else 0 := by
  change (∑ b : I, (if i.val = b.val+s then (1:ℂ) else 0) *
    (if b = a then 1 else 0)) = _
  simp [mul_ite]

/-- Entries in the doubled path. For k = 0 the last two terms add. -/
theorem path_entry (i : O) (a : I) (k : ℕ) (g d c : ℂ) :
    rectanglePath I O k g d c (axis a) i =
      (if i.val = a.val+1 then g else 0) +
      (if i.val = a.val then d else 0) +
      (if i.val = a.val-k then c else 0) := by
  simp only [rectanglePath,LinearMap.add_apply,LinearMap.smul_apply,PiLp.add_apply,
    PiLp.smul_apply,smul_eq_mul,step_entry,mul_ite,mul_one,mul_zero,add_zero,sub_eq_add_neg]

namespace Plan
variable {α : ℝ} {k H : ℕ} (P : Plan α k)

def path (H : ℕ) (c : ℝ → ℂ) (s : P.Slot H) :=
  rectanglePath (P.labelsAt H 0 s) (P.labelsAt H (-1) s) k
    (P.G.forward H (P.frequency H s)) (chirpEndpoint α H (k+2) (P.frequency H s))
    (scaled H k c (P.frequency H s))

theorem direct_sum (H : ℕ) (c : ℝ → ℂ) :
    P.paths H c = pathSum (P.path H c) := rfl

/-- Pick the center of the actual retained time interval. A.1 ensures
that the physical tests there are the same throughout the rectangle. -/
theorem slot_labels (h : P.Ready H) (s : P.Slot H) :
    let v := P.frequency H s
    let y := s.1.val.2.mid
    let q := speedAt α v
    v ∈ Ioo (0:ℝ) 1 ∧ 0 < q ∧ y ∈ Ioo 0 q ∧
      labels 0 q y = P.labelsAt H 0 s ∧ labels (-1) q y = P.labelsAt H (-1) s := by
  intro v y q
  letI : NeZero (P.L H s.1.val) := ⟨(h.2 _ s.1.property).ne'⟩
  obtain ⟨j,t⟩ := P.tile_mem s.1.property
  have b : (v,y) ∈ P.box s.1.val := ⟨(Seg.carrier_mem (P.part_fits j) s.2.val).mp
    s.2.property,time_mid t P.hp⟩
  obtain ⟨a,d,e,f⟩ := P.rectangle s.1.property b
  exact ⟨a,d.1.trans d.2,d,e,f⟩

end Plan

end Rect
end Chirp
#print axioms Chirp.Rect.path_entry
#print axioms Chirp.Rect.Plan.direct_sum
#print axioms Chirp.Rect.Plan.slot_labels
