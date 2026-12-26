import SharpSpectrum
import ResonantLower
import ShortReturn
import PathPerturbation

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast
open Rect Expansion

def stepSize (k : ℕ) (e : ℝ) (c : ℂ) := (e:ℂ)^(k+1)*c

/-- A single real bound for the fixed geometry, coefficients and correction. -/
def major (I O : Finset ℤ) (n : ℕ) (α B D : ℝ) :=
  max (sharpCost n α B) (max D (max ((n+1:ℝ)*B^(n+1)) (I.card+O.card+n:ℝ)))

structure ReturnData (I O : Finset ℤ) (n k : ℕ) (α v B M e : ℝ) (g d c : ℂ) : Prop
    extends Point I O n α v B e g d where
  cost : sharpCost n α B ≤ M
  amplitude : ‖c‖ ≤ M
  order : (n+1:ℝ)*B^(n+1) ≤ M
  dims : (I.card+O.card+n:ℝ) ≤ M
  live : c ≠ 0 → k ≤ n+1
  narrow : M*e ≤ 1/2

namespace ReturnData
variable {I O : Finset ℤ} {n k : ℕ} {α v B M e : ℝ} {g d c : ℂ}
  (r : ReturnData I O n k α v B M e g d c)
include r

lemma BM : B ≤ M := (le_max_left _ _).trans ((max_le_iff.mp r.cost).1)
lemma big : 1 ≤ M := r.rates.big.trans r.BM
lemma mp : 0 < M := zero_lt_one.trans_le r.big
lemma ep : 0 < e := r.rates.pos
lemma ni : (I.card:ℝ) ≤ M := by
  linarith [r.dims,Nat.cast_nonneg (α := ℝ) O.card,
    Nat.cast_nonneg (α := ℝ) n]
lemma no : (O.card:ℝ) ≤ M := by
  linarith [r.dims,Nat.cast_nonneg (α := ℝ) I.card,
    Nat.cast_nonneg (α := ℝ) n]
lemma nn : (n:ℝ) ≤ M := by
  linarith [r.dims,Nat.cast_nonneg (α := ℝ) I.card,
    Nat.cast_nonneg (α := ℝ) O.card]

lemma sharp_data : Sharp (rectanglePath I O k g d 0) n α v e M g :=
  r.toPoint.sharp _ r.cost

lemma gap : 0 < n → 1/2 ≤ ‖g‖ := r.sharp_data.gap

lemma z_bound : ‖stepSize k e c‖ ≤ M * e^(k+1) := by
  rw [stepSize,norm_mul,norm_pow,Complex.norm_of_nonneg r.ep.le,mul_comm]
  exact mul_le_mul_of_nonneg_right r.amplitude (pow_nonneg r.ep.le _)

lemma z_small : ‖stepSize k e c‖ ≤ M*e :=
  r.z_bound.trans (mul_le_mul_of_nonneg_left
    (power_bound r.ep.le r.rates.unit k) r.mp.le)

lemma d_small : ‖d‖ ≤ M*e :=
  r.rates.size.trans (mul_le_mul_of_nonneg_right r.BM r.ep.le)

lemma ratio : ‖-d/g‖ ≤ M*e :=
  r.rates.ratio.trans (mul_le_mul_of_nonneg_right r.BM r.ep.le)

lemma pivot_upper : ‖pivot n g d‖ ≤ M*e^(n+1) := by
  have h := r.rates.bp
  have u : B^(n+1) ≤ M :=
    (le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n] :
      1 ≤ (n+1:ℝ))).trans r.order
  exact (r.rates.size_bound n).trans (mul_le_mul_of_nonneg_right u (pow_nonneg r.ep.le _))

theorem pivot_lower : e^(n+1) ≤ 2*M*‖pivot n g d‖ := by
  let A := rectanglePath I O k g d 0
  have m := r.mp
  have p := r.ep
  have w := r.sharp_data.weight_lower
  have wp : 0 < W α n v := lt_of_lt_of_le (by positivity) w
  have u : 1/2 ≤ A.singularValues n / (e^(n+1)*W α n v) :=
    by linarith [r.narrow,(abs_le.mp r.sharp_data.relative).1,
      mul_le_mul_of_nonneg_left (show e^2 ≤ e from power_bound p.le r.rates.unit 1) m.le]
  have y := ((le_div_iff₀ (by positivity : 0 < e^(n+1)*W α n v)).mp u).trans
    (r.shape.sharp_upper k r.toPoint.nz)
  have z := mul_le_mul_of_nonneg_left ((div_le_iff₀ m).mp w)
    (by positivity : 0 ≤ e^(n+1))
  linarith [mul_le_mul_of_nonneg_left y m.le]

end ReturnData

end Paths
end Chirp
#print axioms Chirp.Paths.ReturnData.pivot_upper
#print axioms Chirp.Paths.ReturnData.pivot_lower
