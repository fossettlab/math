import PathRecurrence

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast

variable {I O : Finset ℤ} {n k : ℕ} {g d z : ℂ}

lemma seg_energy (x : Coeff (segment n)) :
    ‖x‖^2 = ∑ j ∈ Finset.range n, ‖val x j‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  symm
  have mem (j : ℕ) (h : j ∈ Finset.range n) : (j:ℤ) ∈ segment n := by
    rw [mem_seg]
    rw [Finset.mem_range] at h
    omega
  apply Finset.sum_bij (fun (j : ℕ) h => (⟨j,mem j h⟩ : segment n))
  · intros; exact Finset.mem_univ _
  · intro a _ b _ e
    exact Int.ofNat_injective (congrArg Subtype.val e)
  · intro i _
    have m := mem_seg.mp i.property
    refine ⟨i.val.toNat,Finset.mem_range.mpr (by omega),Subtype.ext ?_⟩
    exact Int.toNat_of_nonneg m.1
  intro i h
  rw [get x (mem i h)]

lemma initial_energy (x : Coeff I) (n : ℕ) :
    ∑ j ∈ Finset.range n, ‖val x j‖^2 ≤ ‖x‖^2 := by
  have b := pow_le_pow_left₀ (norm_nonneg _) (step_bound I (segment n) 0 x) 2
  rw [seg_energy] at b
  apply le_trans _ b
  apply Finset.sum_le_sum
  intro i hi
  have m : (i:ℤ) ∈ segment n := by
    rw [mem_seg]
    rw [Finset.mem_range] at hi
    omega
  rw [get _ m,step_coord]
  simp

/-- Energy of a finite geometric sequence. No singular quotient at r = 1. -/
def geomEnergy (n : ℕ) (r : ℝ) := ∑ j ∈ Finset.range (n+1), (r^j)^2

lemma energy_one (n : ℕ) (r : ℝ) : 1 ≤ geomEnergy n r := by
  have h := Finset.single_le_sum (f := fun j : ℕ => (r^j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.succ_pos n))
  simpa [geomEnergy] using h

lemma energy_pos (n : ℕ) (r : ℝ) : 0 < geomEnergy n r := zero_lt_one.trans_le (energy_one _ _)

lemma energy_mono (r : ℝ) {a : ℕ} (h : a ≤ n) : geomEnergy a r ≤ geomEnergy n r :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
    (fun _ _ _ => sq_nonneg _)

lemma energy_mul (n : ℕ) (r : ℝ) : geomEnergy n r * (1-r^2) = 1-(r^2)^(n+1) := by
  unfold geomEnergy
  simp_rw [← pow_mul,mul_comm _ 2,pow_mul]
  exact geom_sum_mul_neg (r^2) _

end Paths
end Chirp
#print axioms Chirp.Paths.seg_energy
#print axioms Chirp.Paths.initial_energy
#print axioms Chirp.Paths.energy_one
#print axioms Chirp.Paths.energy_mul
