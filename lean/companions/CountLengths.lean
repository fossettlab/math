import PathGeometry

open Module MeasureTheory Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Counts
open Forecast Rect Expansion Paths

def depth (q y : ℝ) := lastIndex (labels 0 q y) (labels (-1) q y)
def flag (k n : ℕ) : ℝ := if k ≤ n then 1 else 0
def breadth (q : ℝ) (k : ℕ) := min q (max (1 - k*q) 0)

variable {q y : ℝ} (hp : 0 < q) (hu : q ≤ 1)
include hp hu

/-- At least k+1 common positions iff the translate with index k is below 1. -/
theorem reaches (hy : y ∈ Ioo 0 q) (k : ℕ) :
    k ≤ depth q y ↔ y + k*q < 1 := by
  unfold depth
  have s := physical_shape hp hu hy
  constructor
  · intro h
    have a := s.output k (by omega) (by exact_mod_cast h)
    rw [mem_labels hp,mem_Ico,Int.cast_natCast] at a
    linarith [a.2]
  · intro h
    have a : (k:ℤ) ∈ labels (-1) q y := by
      rw [mem_labels hp,mem_Ico,Int.cast_natCast]
      have p : 0 ≤ (k:ℝ)*q := by positivity
      constructor <;> linarith [hy.1]
    exact_mod_cast s.last _ a

/-- Length of the tail of the path-length distribution at a fixed velocity. -/
theorem tail_mass (k : ℕ) :
    IntegrableOn (fun y => flag k (depth q y)) (Ioo 0 q) ∧
      (∫ y in Ioo 0 q, flag k (depth q y)) = breadth q k := by
  let I := Ioo 0 (breadth q k)
  have sub : I ⊆ Ioo 0 q := Ioo_subset_Ioo le_rfl (min_le_left _ _)
  have eq : EqOn (fun y => flag k (depth q y)) (I.indicator (fun _ => (1:ℝ))) (Ioo 0 q) := by
    intro y hy
    have e : y ∈ I ↔ k ≤ depth q y := by
      rw [reaches hp hu hy]
      simp only [I,breadth,mem_Ioo,hy.1,lt_min_iff,hy.2,lt_max_iff,
        not_lt.mpr hy.1.le,or_false,true_and]
      constructor <;> intro h <;> linarith
    simp only [indicator,flag,e]
  have hi := ((const_int 0 q 1).mono_set Ioo_subset_Ico_self).indicator
    (show MeasurableSet I from measurableSet_Ioo)
  refine ⟨hi.congr_fun eq.symm measurableSet_Ioo,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo eq,setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right sub,setIntegral_const,Real.volume_real_Ioo,
    smul_eq_mul,mul_one,sub_zero,max_eq_left]
  exact le_min hp.le (le_max_right _ _)

omit hu in
lemma sum_breadth (K : ℕ) :
    (∑ i ∈ Finset.range K, breadth q i) = 1 - max (1 - K*q) 0 := by
  induction K with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,breadth,Nat.cast_succ]
    rcases le_total (1-k*q) 0 with l|l
    · rw [max_eq_right l,min_eq_right hp.le,max_eq_right (by linarith)]
      ring
    rw [max_eq_left l]
    rcases le_total (1-k*q) q with u|u
    · rw [min_eq_right u,max_eq_right (by linarith)]
      ring
    rw [min_eq_left u,max_eq_left (by linarith)]
    ring

end Counts
end Chirp
#print axioms Chirp.Counts.reaches
#print axioms Chirp.Counts.tail_mass
#print axioms Chirp.Counts.sum_breadth
