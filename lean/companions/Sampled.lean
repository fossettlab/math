import Reduction

open Forecast Module
noncomputable section
namespace Chirp

abbrev Window (H : ℕ) := EuclideanSpace ℂ (Fin (2*H))

/-- Reversed physical row r = 2H-1-i. Coefficients are indexed by physical lag. -/
def sampled (H : ℕ) (h : ℕ → ℂ) : Window H →ₗ[ℂ] Window H :=
  Matrix.toEuclideanLin (Matrix.of fun i s : Fin (2*H) => h (i.rev.val + s.val + 1))

theorem lag_index {H : ℕ} (i s : Fin (2*H)) :
    ((i.rev.val + s.val + 1 : ℕ) : ℤ) =
      (H : ℤ) - (((i.val : ℤ) - H) - s.val) := by
  rw [Fin.val_rev]
  omega

theorem sharp_support {H : ℕ} (h : ℕ → ℂ) (cut : ∀ k, H < k → h k = 0)
    (i s : Fin (2*H)) (nz : h (i.rev.val + s.val + 1) ≠ 0) :
    H ≤ i.val ∧ s.val < H ∧ s.val ≤ i.val - H := by
  have le := le_of_not_gt (fun e => nz (cut _ e))
  rw [Fin.val_rev] at le
  omega

abbrev Coeff (I : Finset ℤ) := EuclideanSpace ℂ I

def stepMap (I O : Finset ℤ) (k : ℤ) : Coeff I →ₗ[ℂ] Coeff O :=
  Matrix.toEuclideanLin (Matrix.of fun (i : O) (s : I) =>
    if i.val = s.val + k then (1 : ℂ) else 0)

lemma step_energy (I O : Finset ℤ) (k : ℤ) (x : Coeff I) (i : O) :
    ‖stepMap I O k x i‖^2 =
      ∑ s : I, if i.val = s.val + k then ‖x s‖^2 else 0 := by
  simp [stepMap, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, ite_mul]
  by_cases ex : ∃ s : I, i.val = s.val + k
  · obtain ⟨s,hs⟩ := ex
    have e (u : I) : i.val = u.val + k ↔ s = u := by rw [hs]; simp only [add_left_inj, Subtype.ext_iff]
    simp [e]
  · push Not at ex
    simp [ex]

lemma step_bound (I O : Finset ℤ) (k : ℤ) (x : Coeff I) :
    ‖stepMap I O k x‖ ≤ ‖x‖ := by
  suffices h : ‖stepMap I O k x‖^2 ≤ ‖x‖^2 by nlinarith [norm_nonneg x]
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp_rw [step_energy]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro s _
  by_cases ex : ∃ i : O, i.val = s.val + k
  · obtain ⟨i,hi⟩ := ex
    have e (u : O) : u.val = s.val + k ↔ u = i := by rw [← hi]; simp only [Subtype.ext_iff]
    simp [e]
  · push Not at ex
    simp [ex]

/-- The third coefficient includes ε^j. At k=0 it adds to the diagonal. -/
def rectanglePath (I O : Finset ℤ) (k : ℕ) (g d c : ℂ) :=
  g • stepMap I O 1 + d • stepMap I O 0 + c • stepMap I O (-(k : ℤ))

theorem rectangle_bound (I O : Finset ℤ) (k : ℕ) (g d c : ℂ) (x : Coeff I) :
    ‖rectanglePath I O k g d c x‖ ≤ (‖g‖+‖d‖+‖c‖)*‖x‖ := by
  have h (z : ℂ) (r : ℤ) : ‖z • stepMap I O r x‖ ≤ ‖z‖*‖x‖ := by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (step_bound I O r x) (norm_nonneg _)
  simp only [rectanglePath, LinearMap.add_apply, LinearMap.smul_apply, add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (h _ _) (h _ _))) (h _ _))

/-- A full multiplier can have nonzero tails beyond physical lag 2H. -/
lemma sampled_uniform (H : ℕ) (h : ℕ → ℂ) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ k, 0 < k → ‖h k‖ ≤ C)
    (x : Window H) : ‖sampled H h x‖ ≤ (2*(H:ℝ))^2 * C * ‖x‖ := by
  have row (i : Fin (2*H)) : ‖sampled H h x i‖ ≤ (2*(H:ℝ)) * (C * ‖x‖) := by
    change ‖∑ s : Fin (2*H), h (i.rev.val + s.val + 1) * x s‖ ≤ _
    apply (norm_sum_le _ _).trans
    have u : (∑ _s : Fin (2*H), C * ‖x‖) = (2*(H:ℝ)) * (C * ‖x‖) := by simp
    rw [← u]
    apply Finset.sum_le_sum
    intro s _
    rw [norm_mul]
    exact mul_le_mul (hb _ (by omega)) (PiLp.norm_apply_le x s) (norm_nonneg _) hc
  suffices e : ‖sampled H h x‖^2 ≤ ((2*(H:ℝ))^2*C*‖x‖)^2 by
    nlinarith [show 0 ≤ (2*(H:ℝ))^2*C*‖x‖ by positivity]
  rw [PiLp.norm_sq_eq_of_L2]
  refine le_trans (b := ∑ _i : Fin (2*H), (2*(H:ℝ)*(C*‖x‖))^2)
    (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (row i) 2) ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,
    Nat.cast_ofNat]
  have le : 2*(H:ℝ) ≤ (2*(H:ℝ))^2 := by exact_mod_cast
    (show 2*H ≤ (2*H)^2 by nlinarith)
  exact (mul_le_mul_of_nonneg_right le (sq_nonneg _)).trans (by apply le_of_eq; ring)

lemma sampled_bound (H : ℕ) (h : ℕ → ℂ) {C : ℝ} (hc : 0 ≤ C)
    (bound : ∀ k, 0 < k → k ≤ 2*H → ‖h k‖ ≤ C) (pad : ∀ k, 2*H < k → h k = 0)
    (x : Window H) : ‖sampled H h x‖ ≤ (2*(H:ℝ))^2 * C * ‖x‖ := by
  have hb (k : ℕ) (hk : 0 < k) : ‖h k‖ ≤ C := by
    rcases le_or_gt k (2*H) with e|e
    · exact bound k hk e
    · rw [pad k e,norm_zero]; exact hc
  exact sampled_uniform H h hc hb x

variable {ι : Type} [Fintype ι]

abbrev Pack (I : ι → Finset ℤ) := PiLp 2 (fun i => Coeff (I i))

def model (I O : ι → Finset ℤ) (k : ℕ) (g d c : ι → ℂ) : Pack I →ₗ[ℂ] Pack O :=
  pathSum (fun i => rectanglePath (I i) (O i) k (g i) (d i) (c i))

lemma model_bound (I O : ι → Finset ℤ) (k : ℕ) (g d c : ι → ℂ) {m : ℝ}
    (hm : 0 ≤ m) (hb : ∀ i, ‖g i‖ + ‖d i‖ + ‖c i‖ ≤ m) (x : Pack I) :
    ‖model I O k g d c x‖ ≤ m * ‖x‖ := by
  suffices h : ‖model I O k g d c x‖ ^ 2 ≤ (m * ‖x‖)^2 by
    nlinarith [mul_nonneg hm (norm_nonneg x)]
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((rectangle_bound (I i) (O i) k
    (g i) (d i) (c i) (x i)).trans (mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _))) 2

/-- A finite, conditional form of (A.1) for the actual reversed, padded cut and
three diagonals on arbitrary finite input and output label sets. -/
theorem sampled_reduction (H : ℕ) (h : ℕ → ℂ)
    (I O : ι → Finset ℤ) (k : ℕ) (g d c : ι → ℂ)
    (P : Pack I →ₗ[ℂ] Window H) (Q : Pack O →ₗ[ℂ] Window H)
    (hP : finrank ℂ (Pack I) ≤ 2*H) (hQ : finrank ℂ (Pack O) ≤ 2*H)
    (K : Pack I →ₗ[ℂ] Pack I) (L : Pack O →ₗ[ℂ] Pack O) (F : Pack I →ₗ[ℂ] Window H)
    {C m e f δ : ℝ} (hc : 0 ≤ C) (hm : 0 ≤ m) (he : 0 ≤ e) (hf : 0 ≤ f) (hd : 0 ≤ δ)
    (bound : ∀ j, 0 < j → j ≤ 2*H → ‖h j‖ ≤ C) (pad : ∀ j, 2*H < j → h j = 0)
    (hb : ∀ i, ‖g i‖ + ‖d i‖ + ‖c i‖ ≤ m)
    (gp : ∀ u, K u = 0 → ‖LinearMap.adjoint P (P u) - u‖ ≤ e * ‖u‖)
    (gq : ∀ v, L v = 0 → ‖LinearMap.adjoint Q (Q v) - v‖ ≤ f * ‖v‖)
    (col : ∀ u, ‖sampled H h (P u) - Q (model I O k g d c u) - F u‖ ≤ δ * ‖u‖) :
    ∃ (J : Pack I →ₗᵢ[ℂ] Window H) (W : Pack O →ₗᵢ[ℂ] Window H)
      (R D : Window H →ₗ[ℂ] Window H),
      sampled H h = embedded J W (model I O k g d c) + R + D ∧
      finrank ℂ R.range ≤ (2*H - finrank ℂ (Pack I)) + finrank ℂ F.range +
        finrank ℂ K.range + finrank ℂ L.range ∧
      ∀ x, ‖D x‖ ≤ (δ + (2*(H:ℝ))^2*C*e + f*m) * ‖x‖ := by
  have dim : finrank ℂ (Window H) = 2*H := by simp [Window]
  simpa only [dim] using reduction (sampled H h) (model I O k g d c) P Q
    (hP.trans dim.ge) (hQ.trans dim.ge) K L F (by positivity) hm he hf hd
    (sampled_bound H h hc bound pad) (model_bound I O k g d c hm hb) gp gq col

end Chirp
#print axioms Chirp.lag_index
#print axioms Chirp.sharp_support
#print axioms Chirp.rectangle_bound
#print axioms Chirp.sampled_reduction
