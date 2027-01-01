import ShapeAreas

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Shape

open Schedule
variable {j : ℕ}

/-- The area fraction to the left of delay 1/j under constant density. -/
def leftShare (j : ℕ) := ((j:ℝ)-1) / (2*j)

def leftPart (j : ℕ) (q : ℝ) :=
  if q < 1 / j then portion id (j-1) q else 0

lemma leftShare_mem (hj : 2 ≤ j) : leftShare j ∈ Icc (0:ℝ) 1 := by
  have h : (2:ℝ) ≤ j := by exact_mod_cast hj
  have p : 0 < (j:ℝ) := by linarith
  exact ⟨div_nonneg (by linarith) (by positivity),(div_le_one (by positivity)).mpr (by linarith)⟩

lemma portion_integrable (j : ℕ) : IntegrableOn (portion id (j-1)) (Ioo 0 1) :=
  (show Continuous (portion id (j-1)) by unfold portion lengthAt; fun_prop).integrableOn_Icc.mono_set
    Ioo_subset_Icc_self

lemma leftPart_integrable (j : ℕ) : IntegrableOn (leftPart j) (Ioo 0 1) :=
  (portion_integrable j).indicator (measurableSet_Iio (a := 1/(j:ℝ)))

lemma leftPart_eq (hj : 2 ≤ j) {q : ℝ} (hq : 0 < q) :
    leftPart j q = (Ioo (1/(j+1:ℝ)) (1/j)).indicator (fun u => (j+1:ℝ)*u-1) q := by
  have p : (0:ℝ) < j := Nat.cast_pos.mpr (by omega)
  have t : (0:ℝ) < j+1 := by positivity
  unfold leftPart
  by_cases r : q < 1/j
  · rw [if_pos r,portion_eq (by omega) hq.le,id_eq,
      abs_of_nonpos (sub_nonpos.mpr ((lt_div_iff₀' p).mp r).le),
      show q - -(j*q - 1) = (j+1)*q-1 by ring]
    by_cases l : 1/(j+1:ℝ) < q
    · rw [indicator_of_mem (mem_Ioo.mpr ⟨l,r⟩),
        max_eq_left (sub_nonneg.mpr ((div_lt_iff₀' t).mp l).le)]
    rw [indicator_of_notMem (fun h => l h.1),
      max_eq_right (sub_nonpos.mpr ((le_div_iff₀' t).mp (not_lt.mp l)))]
  rw [if_neg r,indicator_of_notMem (fun h => r h.2)]

theorem leftPart_area (hj : 2 ≤ j) :
    (∫ q in Ioo (0:ℝ) 1, leftPart j q) =
      leftShare j * (∫ q in Ioo (0:ℝ) 1, portion id (j-1) q) := by
  have h : (2:ℝ) ≤ j := by exact_mod_cast hj
  have p : 0 < (j:ℝ) := by linarith
  have t : 0 < (j:ℝ)-1 := by linarith
  have r : 1 / (j:ℝ) < 1 := (Sweep.center_mem hj).2
  have m : 1 / (j+1:ℝ) ≤ 1 / j := one_div_le_one_div_of_le p (le_add_of_nonneg_right zero_le_one)
  have u : Ioo (1/(j+1:ℝ)) (1/j) ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo (by positivity) r.le
  rw [setIntegral_congr_fun measurableSet_Ioo (fun q hq => leftPart_eq hj hq.1),
    setIntegral_indicator measurableSet_Ioo,inter_eq_self_of_subset_right u,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le m,
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      intervalIntegrable_const,intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    integral_id,smul_eq_mul,(unit_areas hj).2,leftShare,
    show (j:ℝ)^2-1 = (j-1:ℝ)*(j+1) by ring]
  field_simp
  ring

end Shape
end Chirp
#print axioms Chirp.Shape.leftShare_mem
#print axioms Chirp.Shape.leftPart_eq
#print axioms Chirp.Shape.leftPart_area
