import CausalPair

open Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Causal
open ContinuousLinearMap Expansion Paths Counts
open scoped ComplexConjugate
local notation "δ₀" => impulse 0
variable {M N n H : ℕ} {ρ τ : ℝ} {h : ℕ → ℂ}
variable {t : ℝ} {L U V E : Op} {d : ℕ}

lemma Pair.orthogonal_error (p : Pair L U V t) (ht : 0 ≤ t) {f : Lattice}
    (hf : From f 1) (s : Through (V f) 0) :
    ⟪U f,cross L (V f)-U f⟫_ℂ = 0 := by
  rw [inner_sub_right,← adjoint_inner_left,p.back hf s,inner_smul_left,scale_conj,
    inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,p.norm ht]
  simp [scale,mul_pow]

/-- Equality would give another singular vector supported on a strictly
shorter interval. This is where the strict count survives multiplicities. -/
theorem Pair.strict (p : Pair L U V t) (ht : 0 ≤ t) (q : Short L t d (V δ₀))
    {f : Lattice} (hf : From f 1) (s : Through (V f) 0) (n : V f ≠ 0) :
    t * ‖V f‖ < ‖cross L (V f)‖ := by
  have z : cross L (V f)-U f ≠ 0 := by
    intro a
    apply n
    have start := p.inp.toFuture q.start hf
    apply q.shorter _ s (start.tighter (by omega))
    unfold Eigen
    rw [sub_eq_zero.mp a]
    exact p.back hf s
  have b := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (p.orthogonal_error ht hf s)
  rw [add_comm,sub_add_cancel] at b
  rw [← p.norm ht]
  nlinarith [norm_nonneg (cross L (V f)),norm_nonneg (U f),norm_pos_iff.mpr z]

theorem finite_strict (pad : ∀ j, M < j → h j = 0)
    (p : Pair (kernel M h) U V t) (ht : 0 ≤ t)
    (q : Short (kernel M h) t d (V δ₀)) (dm : d ≤ M)
    {f : Lattice} (hf : From f 1) (s : Through (V f) 0) :
    put behind (get (@behind M) (V f)) = V f ∧
    (V f ≠ 0 → t * ‖get (@behind M) (V f)‖ < ‖hankel M h (get behind (V f))‖) := by
  have start := p.inp.toFuture q.start hf
  have a := past_recover (M := M) s (start.tighter (by omega))
  refine ⟨a,fun z => ?_⟩
  have e := p.strict ht q hf s z
  rw [padded pad,put_norm _ ahead_inj] at e
  rw [← put_norm _ behind_inj,a]
  exact e

end Causal
end Chirp
#print axioms Chirp.Causal.Pair.orthogonal_error
#print axioms Chirp.Causal.Pair.strict
#print axioms Chirp.Causal.finite_strict
