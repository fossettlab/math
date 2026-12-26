import PathEnergy

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast

namespace Shape
variable {I O : Finset ℤ} {n k : ℕ} {g d z : ℂ} (S : Shape I O n)

include S

lemma before (x : Coeff I) {i : ℤ} (h : i < 0) : val x i = 0 :=
  off x (fun m => h.not_ge (S.nonneg _ m))

lemma common_bound (x : Coeff I) {L : ℝ}
    (h : ∀ i : ℕ, i ≤ n → ‖g * val x ((i:ℤ)-1) + d * val x i‖ ≤ L)
    (hg : 0 < n → g ≠ 0) (hd : ‖-d/g‖ ≤ 1) (a : ℕ) (le : a ≤ n) :
    ‖pivot n g d * val x a‖ ≤ ‖-d/g‖^(n-a) * ((1+a*‖-d/g‖)*L) := by
  have b := propagate x h (S.before _ (by norm_num)) hg hd a le
  have e : pivot n g d = (-d/g)^(n-a)*pivot a g d := by
    unfold pivot
    rw [mul_left_comm,← pow_add,Nat.sub_add_cancel le]
  rw [e,mul_assoc,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left b (by positivity)

/-- Exact triangular inverse formula for each common input coordinate,
with the diagonal power left on the input side. Valid even at d = 0. -/
theorem weighted_rows (k : ℕ) (x : Coeff I) (hg : 0 < n → g ≠ 0) :
    ∀ a : ℕ, a ≤ n →
      pivot a g d * val x a =
        ∑ j ∈ Finset.range (a+1), (-d/g)^j * val (rectanglePath I O k g d 0 x) j := by
  intro a
  induction a with
  | zero =>
    intro _
    have b := S.output 0 le_rfl (by omega)
    simp only [Finset.sum_range_one,Int.natCast_zero,pow_zero,one_mul,
      val_row _ _ _ _ _ b,zero_sub,S.before x (by norm_num : (-1:ℤ) < 0),mul_zero,
      zero_add,zero_mul,add_zero,pivot,mul_one]
  | succ a ih =>
    intro h
    rw [Finset.sum_range_succ,← ih (by omega),Int.natCast_succ,
      val_row _ _ _ _ _ (S.output _ (by omega) (by omega)),add_sub_cancel_right,
      zero_mul,add_zero,← pivot_step (hg (by omega))]
    abel

lemma coord_sq (k : ℕ) (x : Coeff I) (hg : 0 < n → g ≠ 0) (a : ℕ) (le : a ≤ n) :
    ‖pivot n g d‖^2 * ‖val x a‖^2 ≤
      (‖-d/g‖^(n-a))^2 * (geomEnergy n ‖-d/g‖ * ‖rectanglePath I O k g d 0 x‖^2) := by
  let y := rectanglePath I O k g d 0 x
  have e : pivot n g d = (-d/g)^(n-a)*pivot a g d := by
    unfold pivot
    rw [mul_left_comm,← pow_add,Nat.sub_add_cancel le]
  rw [← mul_pow,← norm_mul,e,mul_assoc,S.weighted_rows k x hg a le,norm_mul,norm_pow,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have t := norm_sum_le (Finset.range (a+1)) (fun j : ℕ => (-d/g)^j * val y j)
  simp only [norm_mul,norm_pow] at t
  apply (pow_le_pow_left₀ (norm_nonneg _) t 2).trans
  apply (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
  exact mul_le_mul (energy_mono _ le) (initial_energy y _) (by positivity) (energy_pos _ _).le

/-- Apply Cauchy-Schwarz to each triangular row and sum the reverse
geometric progression. The factor is independent of the exterior sizes. -/
theorem coercive (k : ℕ) (x : Coeff I)
    (supp : ‖x‖^2 = ∑ j ∈ Finset.range (n+1), ‖val x j‖^2) (hg : 0 < n → g ≠ 0) :
    ‖pivot n g d‖ * ‖x‖ ≤ geomEnergy n ‖-d/g‖ * ‖rectanglePath I O k g d 0 x‖ := by
  have h := energy_pos n ‖-d/g‖
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,supp,Finset.mul_sum]
  apply (Finset.sum_le_sum fun i hi => S.coord_sq (d := d) k x hg i
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans_eq
  rw [← Finset.sum_mul]
  have e : (∑ i ∈ Finset.range (n+1), (‖-d/g‖^(n-i))^2) = geomEnergy n ‖-d/g‖ := by
    simpa only [Nat.add_sub_cancel,geomEnergy] using
      Finset.sum_range_reflect (fun i => (‖-d/g‖^i)^2) (n+1)
  rw [e]
  ring

end Shape

end Paths
end Chirp
#print axioms Chirp.Paths.Shape.weighted_rows
#print axioms Chirp.Paths.Shape.coercive
