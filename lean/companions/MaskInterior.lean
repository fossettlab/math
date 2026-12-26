import MaskCancellation

open MeasureTheory Set Filter Topology Module
open scoped ContDiff Classical
noncomputable section
namespace Chirp
namespace Correction
open Expansion Rect Paths Counts
namespace Design
variable {α b δ ν η v l u : ℝ} {k H : ℕ} (D : Design α k b δ)

lemma zeta_nonzero : D.zeta v ≠ 0 ↔
    D.lo < v ∧ v < D.hi ∧ (v < α-D.w ∨ α+D.w < v) := by
  have u (x : ℝ) : 1-edgeStep D.w x ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (edge_range _ _).2,sub_le_self _ (edge_range _ _).1⟩
  simp only [Ne,zeta,mul_eq_zero,sub_eq_zero,eq_comm (a := (1:ℝ)),
    unit_eq (u _) (u _),sub_eq_self,edge_zero D.width,lo,hi]
  grind

/-- Exact ordinary support. Its closure can touch the outer level but
neither the endpoints of the path region nor the branch frequency. -/
theorem nonzero_iff :
    D.c v ≠ 0 ↔ D.lo < v ∧ v < D.hi ∧ (v < α-D.w ∨ α+D.w < v) ∧ W α k v < b-δ := by
  rw [c,neg_mul,neg_ne_zero,mul_ne_zero_iff,Complex.ofReal_ne_zero,fraction,
    mul_ne_zero_iff,D.zeta_nonzero,Ne,theta_zero D.margin,not_le]
  constructor
  · exact fun ⟨⟨⟨r,t,a⟩,y⟩,_⟩ => ⟨r,t,a,y⟩
  rintro ⟨r,t,a,y⟩
  have h : v ∈ D.safe :=
    ⟨⟨r.le,t.le⟩,a.imp (fun u => u.le) (fun u => u.le)⟩
  obtain ⟨hv,_,_,act⟩ := D.safe_spec h
  exact ⟨⟨⟨r,t,a⟩,y⟩,D.coefficient_ne hv act⟩

/-- The active return speed stays a fixed distance from both forbidden
endpoints, uniformly over the closed support. -/
theorem speed_margin (hk : k ≠ 0) (m : v ∈ tsupport D.c) :
    1/((k:ℝ)+2) + D.w/α ≤ speedAt α v ∧ speedAt α v ≤ 1/(k:ℝ) - D.w/α := by
  have h := (D.support m).1
  have p : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  rw [speedAt,if_pos (h.2.trans_lt (D.active_margin hk).1)]
  have a := D.pos
  constructor
  · refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h.1 a.le)
    unfold lo leftEdge
    field_simp
  refine le_trans (div_le_div_of_nonneg_right h.2 a.le) (le_of_eq ?_)
  rw [hi,rightEdge,if_neg hk]
  field_simp

theorem derivative_support (n : ℕ) : tsupport (iteratedDeriv n D.c) ⊆ tsupport D.c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

theorem derivative_bound (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v, ‖iteratedDeriv n D.c v‖ ≤ B := by
  obtain ⟨B,h⟩ := (show IsCompact (tsupport D.c) from D.compact).exists_bound_of_continuousOn
    (D.smooth.continuous_iteratedDeriv n (finite_order n)).continuousOn
  refine ⟨max B 0,le_max_right _ _,fun v => ?_⟩
  by_cases m : v ∈ tsupport D.c
  · exact (h v m).trans (le_max_left _ _)
  have z : iteratedDeriv n D.c v = 0 :=
    Classical.byContradiction fun e => m (D.derivative_support n (subset_closure e))
  rw [z,norm_zero]
  exact le_max_right _ _

end Design
end Correction
end Chirp
#print axioms Chirp.Correction.Design.nonzero_iff
#print axioms Chirp.Correction.Design.derivative_support
#print axioms Chirp.Correction.Design.derivative_bound
#print axioms Chirp.Correction.Design.speed_margin
