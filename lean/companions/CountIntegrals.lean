import CountRows
import CarrierLimit

open Module MeasureTheory Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Counts
open Forecast Rect Expansion Paths

variable {α v q : ℝ}

/-- The first integration in Section 4. A single formula works for the
strict transition test and for counting only the strong singular values. -/
theorem row_integral (hp : 0 < q) (hu : q ≤ 1) (k : ℕ) (z : ℝ) :
    IntegrableOn (fun y => score k (depth q y) z) (Ioo 0 q) ∧
    (∫ y in Ioo 0 q, score k (depth q y) z) =
      1 - breadth q k + (breadth q k - breadth q (k+1))*z := by
  obtain ⟨p,a⟩ := position_mass hp hu
  obtain ⟨l,b⟩ := tail_mass hp hu k
  obtain ⟨r,c⟩ := tail_mass hp hu (k+1)
  refine ⟨(p.sub l).add ((l.sub r).mul_const z),?_⟩
  change (∫ y in Ioo 0 q, positions q y - flag k (depth q y) +
    (flag k (depth q y) - flag (k+1) (depth q y))*z) = _
  rw [integral_add,integral_sub p l,integral_mul_const,integral_sub l r,a,b,c]
  · exact p.sub l
  · exact (l.sub r).mul_const z

lemma speed_min (ha : 0 < α) (v : ℝ) : speedAt α v = min (v/α) 1 := by
  unfold speedAt
  split
  · rename_i h
    exact (min_eq_left ((div_lt_one ha).mpr h).le).symm
  rename_i h
  exact (min_eq_right ((one_le_div ha).mpr (not_lt.mp h))).symm

def densityAt (α : ℝ) (k : ℕ) (g : ℝ → ℝ) (v : ℝ) :=
  1 - Chirp.tail α k v + layer α k v * g v

theorem slice_integral (ha : 0 < α) (ht : α < 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (k : ℕ) (g : ℝ → ℝ) :
    IntegrableOn (fun y => score k (depth (speedAt α v) y) (g v)) (Ioo 0 (speedAt α v)) ∧
      (∫ y in Ioo 0 (speedAt α v), score k (depth (speedAt α v) y) (g v)) =
        densityAt α k g v := by
  obtain ⟨l,u⟩ := speed_domain ha ht hv
  obtain ⟨i,e⟩ := row_integral (hv.1.trans_le l) u k (g v)
  refine ⟨i,e.trans ?_⟩
  rw [speed_min ha]
  rfl

def test (α : ℝ) (k : ℕ) (b v : ℝ) : ℝ := if contributes α k b v then 1 else 0

lemma test_measurable (α : ℝ) (k : ℕ) (b : ℝ) : MeasurableSet {v | contributes α k b v} := by
  have h : Continuous (fun v => b * Chirp.wave k v) := by unfold Chirp.wave; fun_prop
  exact measurableSet_lt h.measurable measurable_const

theorem density_integral (α : ℝ) (k : ℕ) (b : ℝ) :
    IntegrableOn (densityAt α k (test α k b)) (Ioo 0 1) ∧
      (∫ v in Ioo (0:ℝ) 1, densityAt α k (test α k b) v) = curve α k b := by
  have c := (const_int 0 1 1).mono_set Ioo_subset_Ico_self
  have l := tail_int α k
  have u : IntegrableOn (fun v => if contributes α k b v then layer α k v else 0) (Ioo 0 1) :=
    (layer_int α k).indicator (test_measurable α k b)
  unfold densityAt
  simp only [test,mul_ite,mul_one,mul_zero]
  refine ⟨(c.sub l).add u,?_⟩
  rw [integral_add,integral_sub c l,setIntegral_const,Real.volume_real_Ioo]
  · norm_num [curve,plateau,contributes]
    rfl
  · exact c.sub l
  · exact u

end Counts
end Chirp
#print axioms Chirp.Counts.row_integral
#print axioms Chirp.Counts.slice_integral
#print axioms Chirp.Counts.density_integral
