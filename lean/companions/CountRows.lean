import CountLengths

open Module MeasureTheory Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Counts
open Forecast Rect Expansion Paths

def positions (q y : ℝ) : ℝ := (depth q y:ℝ) + 1

variable {q y z : ℝ}

/-- The number of common positions integrates to one, with the cutoff
chosen separately for each velocity, however small. -/
theorem position_mass (hp : 0 < q) (hu : q ≤ 1) :
    IntegrableOn (positions q) (Ioo 0 q) ∧ (∫ y in Ioo 0 q, positions q y) = 1 := by
  obtain ⟨K,hK⟩ := exists_nat_gt (1/q)
  have hk := (div_lt_iff₀ hp).mp hK
  let f := fun i y => flag i (depth q y)
  have eq : EqOn (fun y => ∑ i ∈ Finset.range K, f i y) (positions q) (Ioo 0 q) := by
    intro y hy
    have l : depth q y < K := by
      by_contra! ge
      linarith [hy.1,(reaches hp hu hy K).mp ge]
    have e : (Finset.range K).filter (fun i => i ≤ depth q y) =
        Finset.range (depth q y + 1) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    change (∑ i ∈ Finset.range K, if i ≤ depth q y then (1:ℝ) else 0) = positions q y
    rw [Finset.sum_boole,e,Finset.card_range,Nat.cast_add,Nat.cast_one]
    rfl
  have hi (i) (_ : i ∈ Finset.range K) : Integrable (f i) (volume.restrict (Ioo 0 q)) :=
    (tail_mass hp hu i).1
  refine ⟨IntegrableOn.congr_fun (integrable_finsetSum _ hi) eq measurableSet_Ioo,?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioo eq,integral_finsetSum _ hi]
  unfold f
  simp_rw [(tail_mass hp hu _).2]
  rw [sum_breadth hp,max_eq_right (by linarith),sub_zero]

/-- For a path with n+1 common positions, remove one if n ≥ k, and restore
the transition contribution z exactly at n = k. -/
def score (k n : ℕ) (z : ℝ) : ℝ :=
  n + 1 - flag k n + (flag k n - flag (k+1) n)*z

theorem score_cases (k n : ℕ) (z : ℝ) :
    score k n z = if n < k then (n:ℝ)+1 else if n = k then n+z else n := by
  rcases lt_trichotomy n k with h|rfl|h
  · simp [score,flag,h,h.not_ge,show ¬ k+1 ≤ n by omega]
  · simp [score,flag]
  simp [score,flag,h.le,h.not_gt,h.ne',show k+1 ≤ n by omega]

lemma score_bounds (k n : ℕ) (hz : z ∈ Icc (0:ℝ) 1) :
    0 ≤ score k n z ∧ score k n z ≤ n+1 := by
  rw [score_cases]
  split_ifs <;> constructor <;> linarith [hz.1,hz.2,Nat.cast_nonneg (α := ℝ) n]

theorem row_bounds (hp : 0 < q) (hu : q ≤ 1) (hy : y ∈ Ioo 0 q)
    (k : ℕ) (hz : z ∈ Icc (0:ℝ) 1) :
    0 ≤ score k (depth q y) z ∧ score k (depth q y) z ≤ weight 0 q y := by
  obtain ⟨l,u⟩ := score_bounds k (depth q y) hz
  refine ⟨l,u.trans ?_⟩
  have a := Finset.card_le_card (Finset.inter_subset_left
    (s₁ := labels 0 q y) (s₂ := labels (-1) q y))
  rw [(physical_shape hp hu hy).length] at a
  unfold weight depth
  exact_mod_cast a

end Counts
end Chirp
#print axioms Chirp.Counts.position_mass
#print axioms Chirp.Counts.score_cases
#print axioms Chirp.Counts.row_bounds
