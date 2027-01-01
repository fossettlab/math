import WeakEstimate

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast
open Rect Expansion

def floorW (α : ℝ) (n : ℕ) := peak α n / 2^(n+1)

lemma floor_pos {α : ℝ} (h : 0 < α) (n : ℕ) : 0 < floorW α n := by
  rw [floorW,peak_sqrt h]
  positivity

/-- All the estimates for one rectangular uncorrected path.
There are n strong values, one last value and only zeros beyond it. -/
structure Sharp {I O : Finset ℤ} (A : Coeff I →ₗ[ℂ] Coeff O)
    (n : ℕ) (α v e C : ℝ) (g : ℂ) : Prop where
  strong : ∀ i : ℕ, i < n → |A.singularValues i - ‖g‖| ≤ C*e
  gap : 0 < n → 1/2 ≤ ‖g‖
  weight_lower : 1/C ≤ W α n v
  weight_upper : W α n v ≤ C
  weak : |A.singularValues n - e^(n+1)*W α n v| ≤ C*e^(n+3)
  relative : |A.singularValues n / (e^(n+1)*W α n v) - 1| ≤ C*e^2
  tail : ∀ i : ℕ, n < i → A.singularValues i = 0

namespace Sharp
variable {I O : Finset ℤ} {A : Coeff I →ₗ[ℂ] Coeff O} {α v e C : ℝ}
  {n : ℕ} {g : ℂ} (s : Sharp A n α v e C g)

include s

lemma relaxed (hp : 0 < e) (hu : e ≤ 1) (hc : 0 < C) :
    |A.singularValues n - e^(n+1) * W α n v| ≤ C*e^(n+2) :=
  s.weak.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hp.le hu (by omega)) hc.le)

theorem rank (hp : 0 < e) (hc : 0 < C) (sm : C*e^2 < 1) :
    finrank ℂ A.range = n+1 := by
  have p : 0 < W α n v := lt_of_lt_of_le (by positivity) s.weight_lower
  have h : 0 < A.singularValues n / (e^(n+1)*W α n v) :=
    by linarith [(abs_le.mp s.relative).1]
  have lo := (lt_div_iff₀ (by positivity : 0 < e^(n+1)*W α n v)).mp h
  rw [zero_mul] at lo
  rw [LinearMap.singularValues_pos_iff_lt_finrank_range] at lo
  exact le_antisymm ((LinearMap.singularValues_eq_zero_iff_le_finrank_range _).mp
    (s.tail _ (Nat.lt_succ_self _))) lo

end Sharp

def sharpCost (n : ℕ) (α B : ℝ) :=
  max (max B (max (weakCost n B) (weakCost n B / floorW α n)))
    (max (1/floorW α n) (B^(n+1)))

namespace Point
variable {I O : Finset ℤ} {n k : ℕ} {α v B e : ℝ} {g d : ℂ}
  (s : Point I O n α v B e g d)
include s

theorem sharp (k : ℕ) {C : ℝ} (cover : sharpCost n α B ≤ C) :
    Sharp (rectanglePath I O k g d 0) n α v e C g := by
  obtain ⟨l,r⟩ := max_le_iff.mp cover
  obtain ⟨i,j⟩ := max_le_iff.mp r
  obtain ⟨b,c⟩ := max_le_iff.mp l
  obtain ⟨a,t⟩ := max_le_iff.mp c
  have p := s.rates.pos
  have cp := s.rates.bp.trans_le b
  have f := floor_pos s.pos n
  have m : floorW α n ≤ W α n v := weight_floor s.pos _ s.freq
  have low : 1/C ≤ W α n v :=
    ((div_le_iff₀ cp).mpr (by rw [mul_comm]; exact (div_le_iff₀ f).mp i)).trans m
  have up : W α n v ≤ C := by
    rw [← s.weight]
    exact (s.rates.main_bound n).trans j
  refine ⟨?_,fun h => s.lower (s.active h),low,up,
    (s.weak k).trans (mul_le_mul_of_nonneg_right a (by positivity)),?_,
    fun _ h => s.shape.sharp_tail k g d h⟩
  · intro i hi
    have o := s.shape.strong_bound k g d 0 hi
    rw [norm_zero,add_zero] at o
    exact o.trans (s.rates.size.trans (mul_le_mul_of_nonneg_right b p.le))
  have w := f.trans_le m
  have u := ((div_le_iff₀ f).mp t).trans (mul_le_mul_of_nonneg_left m cp.le)
  have d0 : 0 < e^(n+1)*W α n v := by positivity
  rw [div_sub_one d0.ne',abs_div,abs_of_pos d0,div_le_iff₀ d0]
  exact (s.weak k).trans ((mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ e^(n+3))).trans_eq
    (by ring))

end Point

/-- Choose one constant even if some of the tile families are empty. -/
theorem uniform_cost {ι : Type} [Fintype ι] (f : ι → ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i, f i ≤ C := by
  refine ⟨1+∑ i, |f i|,le_add_of_nonneg_right (by positivity),fun i => ?_⟩
  exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |f j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))

end Paths
end Chirp
#print axioms Chirp.Paths.Sharp.rank
#print axioms Chirp.Paths.Point.sharp
#print axioms Chirp.Paths.uniform_cost
