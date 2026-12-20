import Dilation

namespace Dilation
open Finset Module
noncomputable section

def grid (p : ℕ) : rootsOfUnity p ℂ →* ℂ :=
  (Units.coeHom ℂ).comp (rootsOfUnity p ℂ).subtype

theorem unit_grid (p : ℕ) [NeZero p] (a : rootsOfUnity p ℂ) : ‖grid p a‖ = 1 :=
  Complex.norm_eq_one_of_mem_rootsOfUnity a.property

theorem dense_grid (δ : ℝ) (hd : 0 < δ) :
    ∃ p : ℕ, p.Prime ∧ ∀ w : ℂ, ‖w‖ = 1 →
      ∃ a : rootsOfUnity p ℂ, dist w (grid p a) < δ := by
  have cont : Continuous (fun x : ℝ => Complex.exp (x * Complex.I)) := by fun_prop
  obtain ⟨ε,he,hclose⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x := 0)) δ hd
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.pi/ε)
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes m
  haveI : NeZero p := ⟨prime.ne_zero⟩
  have pp : (0:ℝ) < p := by exact_mod_cast prime.pos
  refine ⟨p,prime,fun w hw => ?_⟩
  let θ := (w^p).arg / p
  let u := Complex.exp (θ * Complex.I)
  have small : dist θ 0 < ε := by
    rw [Real.dist_eq, sub_zero, show θ = _ from rfl, abs_div, abs_of_pos pp]
    apply (div_lt_iff₀ pp).mpr
    apply lt_of_le_of_lt (Complex.abs_arg_le_pi _)
    have h := (div_lt_iff₀ he).mp (hm.trans_le (by exact_mod_cast hp : (m : ℝ) ≤ p))
    rwa [mul_comm] at h
  have hup : u^p = w^p := by
    have h := Complex.norm_mul_exp_arg_mul_I (w^p)
    rw [norm_pow, hw, one_pow, Complex.ofReal_one, one_mul] at h
    unfold u θ
    rw [← Complex.exp_nat_mul, Complex.ofReal_div, Complex.ofReal_natCast,
      ← mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast prime.ne_zero : (p:ℂ) ≠ 0)]
    exact h
  have hun : ‖u‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg u) prime.ne_zero).mp
    (by rw [← norm_pow, hup, norm_pow, hw, one_pow])
  have root : (w/u)^p = 1 := by
    rw [div_pow, hup, div_self (pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [hw]; norm_num)))]
  refine ⟨rootsOfUnity.mkOfPowEq (w/u) root, ?_⟩
  change dist w (w/u) < δ
  have heq : w - w/u = (w/u) * (u-1) := by
    rw [mul_sub, div_mul_cancel₀ _ (Complex.exp_ne_zero _), mul_one]
  rw [dist_eq_norm, heq, norm_mul, norm_div, hw, hun, div_one, one_mul]
  simpa only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, dist_eq_norm, u]
    using hclose small

def curve (h : ℕ → ℂ) (L : ℕ) (w : ℂ) := ∑ i ∈ range (L+1), h i * w^i

/-- Every center misses some point by at least R. -/
def RadiusLower (h : ℕ → ℂ) (L : ℕ) (R : ℝ) :=
  ∀ c : ℂ, ∃ w : ℂ, ‖w‖ = 1 ∧ R ≤ ‖curve h L w - c‖

theorem margin (h : ℕ → ℂ) (L : ℕ) (R τ : ℝ) (ht : 0 ≤ τ)
    (strict : τ < R) (radius : RadiusLower h L R) :
    ∃ p n : ℕ, p.Prime ∧ L ≤ n ∧ ∀ c : ℂ, ∃ z : rootsOfUnity p ℂ,
      (n+1 : ℝ)*τ^2 < ((n+1-L : ℕ):ℝ) * ‖response (grid p) h L z - c‖^2 := by
  let b := (R+τ)/2
  have hb : τ < b := by unfold b; linarith
  have hb' : b < R := by unfold b; linarith
  have hc : Continuous (curve h L) := by unfold curve; fun_prop
  have hu := (isCompact_sphere (0:ℂ) 1).uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨δ,hd,close⟩ := Metric.uniformContinuousOn_iff.mp hu (R-b) (by linarith)
  obtain ⟨p,hp,sample⟩ := dense_grid δ hd
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have pos : 0 < b^2 - τ^2 := by nlinarith
  obtain ⟨m,hm⟩ := exists_nat_gt ((L:ℝ)*τ^2 / (b^2-τ^2))
  have large := (div_lt_iff₀ pos).mp hm
  refine ⟨p,m+L,hp,by omega,fun c => ?_⟩
  obtain ⟨w,hw,far⟩ := radius c
  obtain ⟨z,hz⟩ := sample w hw
  have near := close w (by simpa [Metric.mem_sphere] using hw)
    (grid p z) (by simpa [Metric.mem_sphere] using unit_grid p z) hz
  rw [dist_eq_norm] at near
  have hn := norm_sub_le (curve h L w - curve h L (grid p z)) (c - curve h L (grid p z))
  rw [sub_sub_sub_cancel_right, norm_sub_rev c] at hn
  have bd : b ≤ ‖curve h L (grid p z) - c‖ := by linarith
  refine ⟨z,?_⟩
  rw [show response (grid p) h L z = curve h L (grid p z) by simp [response,curve],
      show m+L+1-L = m+1 by omega]
  push_cast
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (ht.trans hb.le) bd 2) (by positivity : (0:ℝ) ≤ m+1))
  nlinarith

variable {X S : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup S] [NormedSpace ℂ S]

def Within (step : ℕ → S → X → S) (s : S) (out : ℕ → S → X → X)
    (h : ℕ → ℂ) (L : ℕ) (τ : ℝ) : Prop :=
  ∀ n ≥ L, Budget step s out h L n ((n+1:ℝ)*τ^2)

def Cyclic (X S : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup S] [NormedSpace ℂ S] : Prop :=
  ∀ p n : ℕ, p.Prime → n*(p-1)*finrank ℂ S < finrank ℂ X →
    Coincidence S n (fun a (x : X) => grid p a • x) 1

/-- The factor K is fixed before the input and state spaces are chosen. -/
theorem continuous_growth (h : ℕ → ℂ) (L : ℕ) (R τ : ℝ) (ht : 0 ≤ τ)
    (strict : τ < R) (radius : RadiusLower h L R) :
    ∃ K : ℕ, 0 < K ∧ ∀ (X S : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
      [NormedAddCommGroup S] [NormedSpace ℂ S], Cyclic X S →
      ∀ (step : ℕ → S → X → S) (s : S) (out : ℕ → S → X → X),
      (∀ i, Continuous (fun x => run step s (fun _ => x) i)) →
      Within step s out h L τ → finrank ℂ X ≤ K * finrank ℂ S := by
  obtain ⟨p,n,hp,hl,gap⟩ := margin h L R τ ht strict radius
  haveI : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨n*(p-1)+1,by omega,?_⟩
  intro X S _ _ _ _ top step s out cont gain
  have a := finite_lower step s out (grid p) (unit_grid p) h L n hl _ gap (gain n hl)
    (by rw [Complex.card_rootsOfUnity]; exact top p n hp) (fun i => cont _)
  rw [Complex.card_rootsOfUnity] at a
  exact a.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem linear_growth (h : ℕ → ℂ) (L : ℕ) (R τ : ℝ) (ht : 0 ≤ τ)
    (strict : τ < R) (radius : RadiusLower h L R) :
    ∃ K : ℕ, 0 < K ∧ ∀ (X S : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
      [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ X] [FiniteDimensional ℂ S],
      ∀ (T : ℕ → (S × X) →ₗ[ℂ] S) (out : ℕ → S → X → X),
      Within (fun t s x => T t (s,x)) 0 out h L τ → finrank ℂ X ≤ K * finrank ℂ S := by
  obtain ⟨p,n,hp,hl,gap⟩ := margin h L R τ ht strict radius
  haveI : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨n+1,by omega,?_⟩
  intro X S _ _ _ _ _ _ T out gain
  let step := fun i (s : S) (x : X) => T i (s,x)
  have lin : ∀ t : ℕ, ∃ e : X →ₗ[ℂ] S, ∀ x, e x = run step 0 (fun _ => x) t := by
    intro t
    induction t with
    | zero => exact ⟨0,fun _ => rfl⟩
    | succ t ih =>
      obtain ⟨e,he⟩ := ih
      exact ⟨(T t).comp (e.prod LinearMap.id), fun x => by
        change T t (e x,x) = _
        rw [he]; rfl⟩
  choose e he using lin
  have a := linear_lower step 0 out (grid p) (unit_grid p) h L n hl _ gap (gain n hl)
    (LinearMap.pi (fun i : Fin n => e (i.val+1))) (fun x i => he _ x)
  exact a.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

/- No continuity or linearity assumption at all for the zero-state case. -/
omit [NormedAddCommGroup S] [NormedSpace ℂ S] in
theorem no_memory [Nontrivial X] [Subsingleton S]
    (h : ℕ → ℂ) (L : ℕ) (R τ : ℝ) (ht : 0 ≤ τ)
    (strict : τ < R) (radius : RadiusLower h L R)
    (step : ℕ → S → X → S) (s : S) (out : ℕ → S → X → X)
    (gain : Within step s out h L τ) : False := by
  obtain ⟨p,n,hp,hl,gap⟩ := margin h L R τ ht strict radius
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨u,hu⟩ := exists_ne (0:X)
  let x := (‖u‖ : ℂ)⁻¹ • u
  have hx : ‖x‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hu
  let v := fun a => grid p a • x
  let perm := fun (z : rootsOfUnity p ℂ) (t : ℕ) => Equiv.mulRight ((z^t)⁻¹)
  have card : (Icc L n).card = n+1-L := Nat.card_Icc L n
  have hv : ∀ a, ‖v a‖ = 1 := by intro a; simp [v, norm_smul, unit_grid, hx]
  have a := orbit_center step s out v hv 1 n (fun i a => Subsingleton.elim _ _)
    (Icc L n) (by rw [card]; omega) (fun _ ht => (mem_Icc.mp ht).2)
    (response (grid p) h L) perm ((n+1:ℝ)*τ^2)
  have ex : ∃ c : ℂ, ∀ z, ((Icc L n).card : ℝ) * ‖response (grid p) h L z - c‖^2 ≤
      (n+1:ℝ)*τ^2 := by
    apply a
    intro z b
    refine le_trans (sum_le_sum fun t ht => ?_)
      (gain n hl (fun k => grid p (tone z b k) • x) (fun k _ => hv _))
    rw [tone_output (grid p) h L z b x t (mem_Icc.mp ht).1]
    exact le_rfl
  rw [card] at ex
  obtain ⟨c,hc⟩ := ex
  obtain ⟨z,hz⟩ := gap c
  exact hz.not_ge (hc z)

#print axioms margin
#print axioms continuous_growth
#print axioms linear_growth
#print axioms no_memory
end
end Dilation
