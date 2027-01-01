import MaskCutoff

open MeasureTheory Set Filter Topology Module
open scoped ContDiff Classical
noncomputable section
namespace Chirp
namespace Correction
namespace Design
variable {α b δ ν η v l u : ℝ} {k H : ℕ} (D : Design α k b δ)

theorem band_edges : 0 < D.lo ∧ D.lo < D.hi ∧ D.hi < 1 := by
  obtain ⟨p,_,t⟩ := edges D.pos D.sweep k
  unfold lo hi
  refine ⟨add_pos p D.width,by linarith [D.narrow,D.width],by linarith [D.width]⟩

theorem active_margin (ne : k ≠ 0) : D.hi < α ∧ k * D.hi < α := by
  obtain ⟨h,e⟩ := active_edge D.pos ne
  have t : D.hi < rightEdge α k := sub_lt_self _ D.width
  have p : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ne
  exact ⟨t.trans_le h,(mul_lt_mul_of_pos_left t p).trans_eq e⟩

theorem safe_spec (h : v ∈ D.safe) :
    v ∈ Ioo (0:ℝ) 1 ∧ v ≠ α ∧ 0 < layer α k v ∧ (0 < k → v < α) := by
  have it : v ∈ Ioo (0:ℝ) 1 :=
    ⟨D.band_edges.1.trans_le h.1.1,h.1.2.trans_lt D.band_edges.2.2⟩
  refine ⟨it,?_,(layer_region D.pos it k).mpr ?_,
    fun hk => h.1.2.trans_lt (D.active_margin hk.ne').1⟩
  · rcases h.2 with l|r
    · exact (lt_of_le_of_lt l (sub_lt_self _ D.width)).ne
    exact (lt_of_lt_of_le (lt_add_of_pos_right _ D.width) r).ne'
  exact ⟨(lt_add_of_pos_right _ D.width).trans_le h.1.1,
    h.1.2.trans_lt (sub_lt_self _ D.width)⟩

theorem zeta_support : tsupport D.zeta ⊆ D.safe :=
  closure_minimal (fun _ h => Classical.byContradiction fun e => h (D.zeta_off e)) D.safe_closed

def strips :=
  Icc (leftEdge α k) (leftEdge α k+2*D.w) ∪
  Icc (rightEdge α k-2*D.w) (rightEdge α k) ∪ Icc (α-2*D.w) (α+2*D.w)

theorem strips_compact : IsCompact D.strips :=
  (isCompact_Icc.union isCompact_Icc).union isCompact_Icc

theorem strips_volume : volume.real D.strips ≤ 8*D.w := by
  unfold strips
  refine (measureReal_union_le _ _).trans ((add_le_add_left (measureReal_union_le _ _) _).trans ?_)
  simp only [Real.volume_real_Icc]
  rw [max_eq_left (by linarith [D.width]),max_eq_left (by linarith [D.width]),
    max_eq_left (by linarith [D.width])]
  linarith

theorem exceptional (hv : v ∈ Ioo (0:ℝ) 1) (h : 0 < layer α k v) (m : v ∉ D.core) :
    v ∈ D.strips := by
  have t := (layer_region D.pos hv k).mp h
  simp only [core,strips,mem_Ioo,mem_inter_iff,mem_Icc,mem_union,mem_Iic,mem_Ici] at m t ⊢
  grind

theorem zeta_mass :
    volume.real {v ∈ Ioo (0:ℝ) 1 | 0 < layer α k v ∧ D.zeta v ≠ 1} ≤ 8*D.w := by
  refine (measureReal_mono (s₂ := D.strips) ?_ ?_).trans D.strips_volume
  · rintro x ⟨a,b,c⟩
    exact D.exceptional a b (fun e => c (D.zeta_one.mpr e))
  · exact D.strips_compact.measure_lt_top.ne

end Design
end Correction
end Chirp
#print axioms Chirp.Correction.Design.active_margin
#print axioms Chirp.Correction.Design.safe_spec
#print axioms Chirp.Correction.Design.zeta_support
#print axioms Chirp.Correction.Design.strips_volume
#print axioms Chirp.Correction.Design.zeta_mass
