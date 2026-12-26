import CausalSupport

open Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Causal
open ContinuousLinearMap
open scoped ComplexConjugate
local notation "δ₀" => impulse 0

/-- The output side includes the first sample after the cut. The input
side places its last sample at zero. This convention absorbs one lag. -/
def P : Op := (timeMask (Ici 0)).mkContinuous 1 fun x => by
  rw [one_mul]; exact mask_norm _ x
def Q : Op := (timeMask (Iic 0)).mkContinuous 1 fun x => by
  rw [one_mul]; exact mask_norm _ x

variable {x : Lattice}

lemma P_at (x : Lattice) (i : ℤ) : P x i = if 0 ≤ i then x i else 0 := by
  change (Ici (0:ℤ)).indicator x i = _
  simp [Set.indicator]
lemma Q_at (x : Lattice) (i : ℤ) : Q x i = if i ≤ 0 then x i else 0 := by
  change (Iic (0:ℤ)).indicator x i = _
  simp [Set.indicator]

lemma P_future (x : Lattice) : From (P x) 0 :=
  fun i h => by rw [P_at,if_neg (not_le.mpr h)]
lemma Q_past (x : Lattice) : Through (Q x) 0 :=
  fun i h => by rw [Q_at,if_neg (not_le.mpr h)]
lemma P_tail (x : Lattice) : Through (x - P x) (-1) := by
  intro i h
  change x i - P x i = 0
  rw [P_at,if_pos (by omega),sub_self]
lemma Q_tail (x : Lattice) : From (x - Q x) 1 := by
  intro i h
  change x i - Q x i = 0
  rw [Q_at,if_pos (by omega),sub_self]

lemma From.fixed (h : From x 0) : P x = x := by
  apply lp.ext
  funext i
  rw [P_at]; split
  · rfl
  · exact (h i (by omega)).symm
lemma Through.fixed (h : Through x 0) : Q x = x := by
  apply lp.ext
  funext i
  rw [Q_at]; split
  · rfl
  · exact (h i (by omega)).symm

lemma Through.annihilated (h : Through x (-1)) : P x = 0 := by
  apply lp.ext
  funext i
  change P x i = 0
  rw [P_at]; split
  · exact h i (by omega)
  · rfl
lemma From.annihilated (h : From x 1) : Q x = 0 := by
  apply lp.ext
  funext i
  change Q x i = 0
  rw [Q_at]; split
  · exact h i (by omega)
  · rfl

lemma P_norm (x : Lattice) : ‖P x‖ ≤ ‖x‖ := mask_norm _ x
lemma Q_norm (x : Lattice) : ‖Q x‖ ≤ ‖x‖ := mask_norm _ x

lemma inner_P (x y : Lattice) : ⟪P x,y⟫_ℂ = ⟪x,P y⟫_ℂ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  by_cases h : 0 ≤ i <;> simp [P_at,h]

lemma inner_Q (x y : Lattice) : ⟪Q x,y⟫_ℂ = ⟪x,Q y⟫_ℂ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  by_cases h : i ≤ 0 <;> simp [Q_at,h]

/-- The infinite Hankel operator, padded with zeros on the other halves. -/
def cross (T : Op) : Op := P.comp (T.comp Q)

lemma cross_apply (T : Op) (x : Lattice) : cross T x = P (T (Q x)) := rfl

theorem cross_adjoint (T : Op) (x : Lattice) :
    adjoint (cross T) x = Q (adjoint T (P x)) := by
  apply ext_inner_right ℂ
  intro y
  rw [adjoint_inner_left,inner_Q,adjoint_inner_left,cross_apply,inner_P]

end Causal
end Chirp
#print axioms Chirp.Causal.P_tail
#print axioms Chirp.Causal.Q_tail
#print axioms Chirp.Causal.cross_adjoint
