import Sampled
import PathMinMax

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast

variable {I O : Finset ℤ} {n k : ℕ} {g d z : ℂ}

/-- Read with zero extension, also on the two exterior parts of a path. -/
def val (x : Coeff I) (a : ℤ) : ℂ := if h : a ∈ I then x ⟨a,h⟩ else 0

lemma get (x : Coeff I) {a : ℤ} (h : a ∈ I) : val x a = x ⟨a,h⟩ := dif_pos h
lemma off (x : Coeff I) {a : ℤ} (h : a ∉ I) : val x a = 0 := dif_neg h
lemma val_bound (x : Coeff I) (a : ℤ) : ‖val x a‖ ≤ ‖x‖ := by
  by_cases h : a ∈ I
  · rw [get x h]; exact PiLp.norm_apply_le _ _
  rw [off x h,norm_zero]; exact norm_nonneg _

theorem step_coord (I O : Finset ℤ) (r : ℤ) (x : Coeff I) (i : O) :
    stepMap I O r x i = val x (i.val-r) := by
  change (∑ a : I, (if i.val = a.val + r then (1:ℂ) else 0) * x a) = _
  by_cases h : i.val-r ∈ I
  · rw [get x h,Fintype.sum_eq_single (⟨i.val-r,h⟩ : I)]
    · simp
    intro b ne
    rw [if_neg (fun e => ne (Subtype.ext (by dsimp; omega))),zero_mul]
  rw [off x h]
  apply Finset.sum_eq_zero
  intro a _
  rw [if_neg (fun e => h (by rw [e,add_sub_cancel_right]; exact a.property)),zero_mul]

theorem row (k : ℕ) (g d z : ℂ) (x : Coeff I) (i : O) :
    rectanglePath I O k g d z x i =
      g * val x (i.val-1) + d * val x i.val + z * val x (i.val+k) := by
  simp only [rectanglePath,LinearMap.add_apply,LinearMap.smul_apply,PiLp.add_apply,
    PiLp.smul_apply,smul_eq_mul,step_coord,sub_zero,sub_neg_eq_add]

theorem val_row (k : ℕ) (g d z : ℂ) (x : Coeff I) {i : ℤ} (h : i ∈ O) :
    val (rectanglePath I O k g d z x) i =
      g * val x (i-1) + d * val x i + z * val x (i+k) := by
  rw [get _ h,row]

def segment (r : ℕ) : Finset ℤ := Finset.Ico 0 (r:ℤ)

lemma mem_seg {a : ℤ} {r : ℕ} : a ∈ segment r ↔ 0 ≤ a ∧ a < r := Finset.mem_Ico

lemma seg_dim (r : ℕ) : finrank ℂ (Coeff (segment r)) = r := by
  unfold Coeff segment
  rw [finrank_euclideanSpace,Fintype.card_coe,Int.card_Ico]
  simp

lemma back_step (r : ℤ) (ok : ∀ i ∈ I, i+r ∈ O) (x : Coeff I) :
    stepMap O I (-r) (stepMap I O r x) = x := by
  ext i
  rw [step_coord,sub_neg_eq_add,get _ (ok _ i.property),step_coord]
  simp [val]

lemma isometric_step (r : ℤ) (ok : ∀ i ∈ I, i+r ∈ O) (x : Coeff I) :
    ‖stepMap I O r x‖ = ‖x‖ :=
  le_antisymm (step_bound _ _ _ _) (by
    have h := step_bound O I (-r) (stepMap I O r x)
    rwa [back_step r ok] at h)

lemma l1 (x : Coeff I) : ‖x‖ ≤ ∑ i : I, ‖x i‖ := by
  have e : (∑ i : I, EuclideanSpace.single i (x i)) = x := by
    ext j
    simp [WithLp.ofLp_sum,Finset.sum_apply]
  calc
    _ = ‖∑ i : I, EuclideanSpace.single i (x i)‖ := congrArg norm e.symm
    _ ≤ _ := by simpa only [PiLp.norm_single] using
      (norm_sum_le (Finset.univ : Finset I) (fun i => EuclideanSpace.single i (x i)))

lemma bound_coords {B : ℝ} (x : Coeff I) (b : ∀ i : I, ‖x i‖ ≤ B) :
    ‖x‖ ≤ I.card * B :=
  (l1 x).trans (by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => b i))

end Paths
end Chirp
#print axioms Chirp.Paths.step_coord
#print axioms Chirp.Paths.row
#print axioms Chirp.Paths.isometric_step
#print axioms Chirp.Paths.bound_coords
