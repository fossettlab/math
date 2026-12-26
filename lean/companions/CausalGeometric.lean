import CausalSites

open Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Causal
open ContinuousLinearMap Expansion Paths Counts
open scoped ComplexConjugate
local notation "δ₀" => impulse 0
variable {E : Op} {τ ρ r : ℝ} {z w : ℂ} {N : ℕ}

def geometric (N : ℕ) (z : ℂ) : Signal N := WithLp.toLp 2 fun i => z^i.val

lemma geometric_sq (N : ℕ) (z : ℂ) :
    ‖geometric N z‖^2 = ∑ i ∈ Finset.range N, (‖z‖^2)^i := by
  rw [PiLp.norm_sq_eq_of_L2,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  change ‖z^i.val‖^2 = _
  rw [norm_pow,← pow_mul,← pow_mul,mul_comm]

lemma geometric_le (N : ℕ) (hz : ‖z‖ < 1) :
    ‖geometric N z‖^2 ≤ (1-‖z‖^2)⁻¹ := by
  have a := hasSum_geometric_of_lt_one (sq_nonneg ‖z‖)
    (pow_lt_one₀ (norm_nonneg _) hz (by decide : (2:ℕ) ≠ 0))
  rw [geometric_sq,← a.tsum_eq]
  exact a.summable.sum_le_tsum _ (fun _ _ => by positivity)

def testSum (E : Op) (N : ℕ) (z : ℂ) :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, E δ₀ ((i+j:ℕ):ℤ) * z^(i+j)

lemma test_inner (e : Laurent E) (N : ℕ) (z : ℂ) :
    testSum E N z =
      ⟪put ahead (geometric N (conj z)),E (put behind (geometric N z))⟫_ℂ := by
  rw [put_def,put_def,sum_inner,map_sum,testSum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,inner_smul_left,inner_smul_right,inner_delta,e.entry (ahead i) (behind j)]
  simp [geometric,ahead,behind,pow_add]
  ring

/-- Test on two truncated geometric sequences. No bound depends on N. -/
theorem test_bound (e : Laurent E) (ht : 0 ≤ τ) (g : ∀ x, ‖E x‖ ≤ τ*‖x‖)
    (N : ℕ) (hz : ‖z‖ < 1) :
    ‖testSum E N z‖ ≤ τ * (1-‖z‖^2)⁻¹ := by
  have c : ‖geometric N (conj z)‖ = ‖geometric N z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [geometric_sq,geometric_sq,RCLike.norm_conj]
  rw [test_inner e]
  apply (norm_inner_le_norm _ _).trans
  apply (mul_le_mul_of_nonneg_left (g _) (norm_nonneg _)).trans
  rw [put_norm _ ahead_inj,put_norm _ behind_inj,c,mul_left_comm,← sq]
  exact mul_le_mul_of_nonneg_left (geometric_le N hz) ht

end Causal
end Chirp
#print axioms Chirp.Causal.geometric_le
#print axioms Chirp.Causal.test_inner
#print axioms Chirp.Causal.test_bound
