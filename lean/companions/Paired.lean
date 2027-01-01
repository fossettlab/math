import Boundary
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Expansion

open Term

def edges (H : ℝ) (N : ℕ) (Q R : ℕ → ℝ → ℂ) :=
  ∑ t ∈ Finset.range N, (R (t+1) 0 - Q (t+1) 0) / (H:ℂ)^(t+2)

theorem paired {H : ℝ} (hh : 0 < H) {N : ℕ} {φ ψ : ℝ → ℝ} {B Q A R : ℕ → ℝ → ℂ}
    (f : Chain H φ B Q (N+1)) (g : Chain H ψ A R (N+1)) (cancel : Q 0 0 = R 0 0) :
    half φ (B 0) - half ψ (A 0) = edges H N Q R +
      (half φ (B (N+1)) - half ψ (A (N+1))) / (H:ℂ)^(N+1) := by
  rw [f.expand hh,g.expand hh,Finset.sum_range_succ',Finset.sum_range_succ',cancel,edges]
  simp_rw [sub_div]
  rw [Finset.sum_sub_distrib]
  ring

lemma half_norm {φ : ℝ → ℝ} {B : ℝ → ℂ} (hi : IntegrableOn B (Ioi 0)) :
    ‖half φ B‖ ≤ ∫ x in Ioi (0:ℝ), ‖B x‖ := by
  apply norm_integral_le_of_norm_le hi.norm
  filter_upwards with x
  simp [osc_norm]

theorem paired_estimate {H : ℝ} (hh : 0 < H) {N : ℕ} {φ ψ : ℝ → ℝ} {B Q A R : ℕ → ℝ → ℂ}
    (f : Chain H φ B Q (N+1)) (g : Chain H ψ A R (N+1)) (cancel : Q 0 0 = R 0 0)
    {M : ℝ} (mass : (∫ x in Ioi (0:ℝ), ‖B (N+1) x‖) +
      (∫ x in Ioi (0:ℝ), ‖A (N+1) x‖) ≤ M) :
    ‖half φ (B 0) - half ψ (A 0) - edges H N Q R‖ ≤ M/H^(N+1) := by
  rw [paired hh f g cancel,add_sub_cancel_left,norm_div,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hh]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (norm_sub_le _ _).trans ((add_le_add (half_norm (f.integrable _ le_rfl))
    (half_norm (g.integrable _ le_rfl))).trans mass)

theorem sum_remainder {N : ℕ} (hn : 0 < N) {H M : ℝ} (hh : 0 < H) (hm : 0 ≤ M)
    (F : ℤ → ℂ) (bound : ∀ z, ‖F z‖ ≤ (M/weight z^(N+1))/H^(N+1)) :
    Summable (fun z => ‖F z‖) ∧
    ‖(Real.sqrt H:ℂ) * ∑' z, F z‖ ≤ 4*M*Real.sqrt H/H^(N+1) := by
  have s := lattice_bound (H := 1) le_rfl (C := M/H^(N+1)) (by positivity) hn
    (fun z => ‖F z‖) (fun _ => norm_nonneg _) (by
      intro z
      rw [div_right_comm]
      exact bound z)
  refine ⟨s.1,?_⟩
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm s.1).trans s.2)
    (Real.sqrt_nonneg _)).trans
  exact le_of_eq (by ring)

open scoped ContDiff
variable {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (a : Term)

def retained (H : ℝ) (N : ℕ) (v : ℝ) :=
  (Real.sqrt H:ℂ) * ∑ t ∈ Finset.range N, total p (boundary hp a (t+1)) v / (H:ℂ)^(t+2)

theorem retained_rate {δ : ℝ} (hd : 0 < δ) {U : Set ℝ} (hu : IsOpen U)
    (gap : ∀ v ∈ U, ∀ z : ℤ, δ*weight z ≤ |p 0-(v+z)|) (N k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ H : ℝ, 1 ≤ H → ∀ v ∈ U,
      ‖iteratedDeriv k (retained hp a H N) v‖ ≤ M*Real.sqrt H/H^2 := by
  let F := fun t => total p (boundary hp a (t+1))
  choose C hc b using fun t : ℕ => boundary_series hp a hd hu gap (Nat.succ_pos t) k
  refine ⟨∑ t ∈ Finset.range N, C t,Finset.sum_nonneg fun i _ => hc i,?_⟩
  intro H hh v hv
  have pos : 0 < H := by linarith
  let G := fun n (w : ℝ) => (Real.sqrt H:ℂ) *
    ∑ t ∈ Finset.range N, iteratedDeriv n (F t) w / (H:ℂ)^(t+2)
  have h (n : ℕ) (w : ℝ) (hw : w ∈ U) : HasDerivAt (G n) (G (n+1) w) w := by
    have d (t : ℕ) : HasDerivAt (iteratedDeriv n (F t)) (iteratedDeriv (n+1) (F t) w) w := by
      obtain ⟨_,_,e⟩ := boundary_series hp a hd hu gap (Nat.succ_pos t) n
      exact (e w hw).2.2.2
    exact (HasDerivAt.fun_sum (u := Finset.range N)
      (A := fun t y => iteratedDeriv n (F t) y / (H:ℂ)^(t+2))
      (A' := fun t => iteratedDeriv (n+1) (F t) w / (H:ℂ)^(t+2))
      (fun t _ => (d t).div_const _)).const_mul _
  have e : retained hp a H N = G 0 := by ext w; simp [G,F,retained]
  rw [e,successive hu h k v hv]
  unfold G
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_comm (∑ t ∈ Finset.range N, C t),mul_div_assoc,Finset.sum_div]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro t _
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
  exact weaken (div_le_div_of_nonneg_right (b t v hv).2.2.1 (by positivity : 0 ≤ H^(t+2)))
    (hc t) hh (by omega)

end Expansion
end Chirp
#print axioms Chirp.Expansion.paired
#print axioms Chirp.Expansion.paired_estimate
#print axioms Chirp.Expansion.sum_remainder
#print axioms Chirp.Expansion.retained_rate
