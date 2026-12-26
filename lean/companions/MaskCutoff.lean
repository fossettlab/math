import MaskDesign

open MeasureTheory Set Filter Topology Module
open scoped ContDiff Classical
noncomputable section
namespace Chirp
namespace Correction
namespace Design
variable {α b δ ν η v l u : ℝ} {k H : ℕ} (D : Design α k b δ)

def lo := leftEdge α k + D.w
def hi := rightEdge α k - D.w
def safe := Icc D.lo D.hi ∩ (Iic (α-D.w) ∪ Ici (α+D.w))
def core := Icc (leftEdge α k + 2*D.w) (rightEdge α k - 2*D.w) ∩
  (Iic (α-2*D.w) ∪ Ici (α+2*D.w))

/-- Trim both edges of the path region, and leave a hole at the
branch point. At k=0 we keep frequencies on both sides of this hole. -/
def zeta (v : ℝ) :=
  edgeStep D.w (v-leftEdge α k) * edgeStep D.w (rightEdge α k-v) *
    (1 - (1-edgeStep D.w (α-v))*(1-edgeStep D.w (v-α)))

theorem zeta_smooth : ContDiff ℝ ∞ D.zeta := by
  have f := edge_smooth D.w
  unfold zeta
  fun_prop

theorem zeta_range (v : ℝ) : D.zeta v ∈ Icc (0:ℝ) 1 := by
  have u {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 1-x ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  exact unit_mul (unit_mul (edge_range _ _) (edge_range _ _))
    (u (unit_mul (u (edge_range _ _)) (u (edge_range _ _))))

theorem zeta_one : D.zeta v = 1 ↔ v ∈ D.core := by
  have a := edge_range D.w (α-v)
  have b := edge_range D.w (v-α)
  have d := unit_mul (show 1-edgeStep D.w (α-v) ∈ Icc (0:ℝ) 1 from
    ⟨sub_nonneg.mpr a.2,sub_le_self _ a.1⟩) (show 1-edgeStep D.w (v-α) ∈ Icc (0:ℝ) 1 from
    ⟨sub_nonneg.mpr b.2,sub_le_self _ b.1⟩)
  rw [zeta,unit_eq (unit_mul (edge_range _ _) (edge_range _ _))
    ⟨sub_nonneg.mpr d.2,sub_le_self _ d.1⟩,unit_eq (edge_range _ _) (edge_range _ _)]
  simp only [sub_eq_self,mul_eq_zero,sub_eq_zero,eq_comm (a := (1:ℝ)),edge_one D.width,
    core,mem_inter_iff,mem_Icc,mem_union,mem_Iic,mem_Ici]
  grind

theorem safe_closed : IsClosed D.safe :=
  isClosed_Icc.inter (isClosed_Iic.union isClosed_Ici)

theorem zeta_off (hv : v ∉ D.safe) : D.zeta v = 0 := by
  unfold zeta
  by_cases a : v ≤ D.lo
  · rw [(edge_zero D.width).mpr (show v-leftEdge α k ≤ D.w by unfold lo at a; linarith),
      zero_mul,zero_mul]
  by_cases h : D.hi ≤ v
  · rw [(edge_zero D.width).mpr (show rightEdge α k-v ≤ D.w by unfold hi at h; linarith),
      mul_zero,zero_mul]
  have t : v ∉ Iic (α-D.w) ∪ Ici (α+D.w) := fun m =>
    hv ⟨⟨(not_le.mp a).le,(not_le.mp h).le⟩,m⟩
  simp only [mem_union,mem_Iic,mem_Ici,not_or,not_le] at t
  rw [(edge_zero D.width).mpr (show α-v ≤ D.w by linarith [t.1]),
    (edge_zero D.width).mpr (show v-α ≤ D.w by linarith [t.2])]
  ring

end Design
end Correction
end Chirp
#print axioms Chirp.Correction.Design.zeta_smooth
#print axioms Chirp.Correction.Design.zeta_range
#print axioms Chirp.Correction.Design.zeta_one
#print axioms Chirp.Correction.Design.zeta_off
