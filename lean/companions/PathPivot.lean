import PathCoercive

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast

variable {I O : Finset ℤ} {n k : ℕ} {g d z : ℂ}

/-- Impose r consecutive zero output rows as linear constraints. -/
theorem upper_rows (A : Coeff I →ₗ[ℂ] Coeff O) (b : ℤ) (r : ℕ) {t : ℝ}
    (ht : 0 ≤ t)
    (bound : ∀ x, (∀ i : ℤ, b ≤ i → i < b+r → val (A x) i = 0) →
      ‖A x‖ ≤ t*‖x‖) :
    A.singularValues r ≤ t := by
  apply upper A ((stepMap O (segment r) (-b)).comp A) (seg_dim r).le ht
  intro x h
  apply bound
  intro i l u
  let a : segment r := ⟨i-b,mem_seg.mpr ⟨by omega,by omega⟩⟩
  have e := congrArg (fun z : Coeff (segment r) => z a) h
  change stepMap O (segment r) (-b) (A x) a = 0 at e
  rw [step_coord,show a.val - -b = i by dsimp [a]; omega] at e
  exact e

/-- Eliminate the positive common rows with an arbitrary bounded forcing.
The bound depends on its size, with one extra small factor. -/
theorem telescope (x : Coeff I) {L : ℝ}
    (h : ∀ i : ℕ, i < n → ‖g * val x i + d * val x ((i:ℤ)+1)‖ ≤ L)
    (hg : 0 < n → g ≠ 0) (hd : ‖-d/g‖ ≤ 1) :
    ‖d * val x 0 - pivot n g d * val x n‖ ≤ n*‖-d/g‖*L := by
  induction n with
  | zero => simp [pivot]
  | succ n ih =>
    have b := ih (fun i lt => h i (by omega)) (fun p => hg (by omega))
    rw [Int.natCast_succ]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (pivot n g d * val x n) _).trans
    rw [norm_sub_rev (pivot n g d * val x n),pivot_step (hg (by omega)),
      norm_mul,norm_pow]
    exact (add_le_add b (mul_le_mul (power_bound (norm_nonneg _) hd n)
      (h n (by omega)) (norm_nonneg _) (norm_nonneg _))).trans_eq (by push_cast; ring)

namespace Shape
variable (S : Shape I O n)

include S

/-- The signed first row in the sharp problem is exact on the kernel
of rows 1 through n. -/
theorem sharp_pivot (x : Coeff I) (hg : 0 < n → g ≠ 0)
    (ker : ∀ i : ℤ, 1 ≤ i → i < 1+n → val (rectanglePath I O k g d 0 x) i = 0) :
    val (rectanglePath I O k g d 0 x) 0 = pivot n g d * val x n := by
  rw [S.weighted_rows k x hg n le_rfl,Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.mpr (Nat.succ_pos n))]
  · simp
  intro i h ne
  rw [Finset.mem_range] at h
  rw [ker _ (by omega) (by omega),mul_zero]

lemma geometric_input (x : Coeff I) (hg : 0 < n → g ≠ 0)
    (ker : ∀ i : ℤ, 1 ≤ i → i < 1+n → val (rectanglePath I O k g d 0 x) i = 0) :
    ∀ j : ℕ, j ≤ n → val x (n-j:ℕ) = (-d/g)^j * val x n := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro h
    have u := ker (n-j:ℕ) (by omega) (by omega)
    rw [val_row _ _ _ _ _ (S.output _ (by omega) (by omega)),zero_mul,add_zero,
      show ((n-j:ℕ):ℤ)-1 = ((n-(j+1):ℕ):ℤ) by omega,ih (by omega)] at u
    rw [pow_succ',mul_assoc,div_mul_eq_mul_div,eq_div_iff (hg (by omega))]
    linear_combination u

theorem geometric_norm (x : Coeff I) (hg : 0 < n → g ≠ 0)
    (ker : ∀ i : ℤ, 1 ≤ i → i < 1+n → val (rectanglePath I O k g d 0 x) i = 0) :
    Real.sqrt (geomEnergy n ‖-d/g‖) * ‖val x n‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow,Real.sq_sqrt (energy_pos _ _).le,geomEnergy,Finset.sum_mul]
  apply le_trans _ (initial_energy x (n+1))
  rw [← Finset.sum_range_reflect (fun i => ‖val x i‖^2) (n+1)]
  apply Finset.sum_le_sum
  intro j h
  rw [Nat.add_sub_cancel,S.geometric_input x hg ker j (Nat.le_of_lt_succ
    (Finset.mem_range.mp h)),norm_mul,norm_pow,mul_pow]

end Shape

end Paths
end Chirp
#print axioms Chirp.Paths.upper_rows
#print axioms Chirp.Paths.telescope
#print axioms Chirp.Paths.Shape.sharp_pivot
#print axioms Chirp.Paths.Shape.geometric_norm
