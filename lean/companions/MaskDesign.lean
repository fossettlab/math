import MaskLevel
import MaskBand

open MeasureTheory Set Filter Topology Module
open scoped ContDiff Classical
noncomputable section
namespace Chirp
namespace Correction

/-- A frequency edge with a zero strip of width w and a transition of
width w. The width is independent of the tolerance margin δ. -/
def edgeStep (w x : ℝ) := Real.smoothTransition ((x-w)/w)

lemma edge_smooth (w : ℝ) : ContDiff ℝ ∞ (edgeStep w) :=
  Real.smoothTransition.contDiff.comp
    (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => (x-w)/w))

lemma edge_range (w x : ℝ) : edgeStep w x ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

lemma edge_zero {w x : ℝ} (h : 0 < w) : edgeStep w x = 0 ↔ x ≤ w := by
  rw [edgeStep,Real.smoothTransition.zero_iff_nonpos,div_le_iff₀ h,zero_mul,sub_nonpos]

lemma edge_one {w x : ℝ} (h : 0 < w) : edgeStep w x = 1 ↔ 2*w ≤ x := by
  rw [edgeStep,Real.smoothTransition.eq_one_iff_one_le,le_div_iff₀ h]
  constructor <;> intro a <;> linarith

lemma unit_mul {x y : ℝ} (a : x ∈ Icc (0:ℝ) 1) (b : y ∈ Icc (0:ℝ) 1) :
    x*y ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg a.1 b.1,(mul_le_of_le_one_right a.1 b.2).trans a.2⟩

lemma unit_eq {x y : ℝ} (a : x ∈ Icc (0:ℝ) 1) (b : y ∈ Icc (0:ℝ) 1) :
    x*y = 1 ↔ x = 1 ∧ y = 1 := by
  constructor
  · intro h
    exact ⟨le_antisymm a.2 (h ▸ mul_le_of_le_one_right a.1 b.2),
      le_antisymm b.2 (h ▸ mul_le_of_le_one_left b.1 a.2)⟩
  rintro ⟨rfl,rfl⟩
  exact one_mul _

structure Design (α : ℝ) (k : ℕ) (b δ : ℝ) where
  pos : 0 < α
  sweep : α < 1
  margin : 0 < δ
  level : 2*δ < b
  w : ℝ
  width : 0 < w
  narrow : 4*w < rightEdge α k - leftEdge α k

variable {α b δ ν η v l u : ℝ} {k H : ℕ}

theorem design_exists (ha : 0 < α) (ht : α < 1) (k : ℕ) (hd : 0 < δ)
    (hb : 2*δ < b) (hn : 0 < ν) :
    ∃ D : Design α k b δ, 8*D.w < ν := by
  let s := rightEdge α k - leftEdge α k
  have p : 0 < s := sub_pos.mpr (edges ha ht k).2.1
  let w := min (ν/10) (s/8)
  have l : 0 < w := lt_min (by positivity) (by positivity)
  have u : 4*w < s := by linarith [show w ≤ s/8 from min_le_right _ _]
  refine ⟨⟨ha,ht,hd,hb,w,l,u⟩,?_⟩
  change 8*w < ν
  linarith [show w ≤ ν/10 from min_le_left _ _]

end Correction
end Chirp
#print axioms Chirp.Correction.edge_smooth
#print axioms Chirp.Correction.edge_one
#print axioms Chirp.Correction.design_exists
