import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic
import Antipodes

/-! Finite block obstruction, Section 4 of the dilation paper. -/
namespace Dilation
open Finset
noncomputable section

variable {G X S Z : Type}

def run (step : ℕ → S → X → S) (s : S) (w : ℕ → X) : ℕ → S
  | 0 => s
  | n+1 => step n (run step s w n) (w n)

/-- Coincidence for constant words implies coincidence for every phase word. -/
theorem words (step : ℕ → S → X → S) (s : S) (v : G → X) (b : G)
    (n : ℕ) (h : ∀ i : Fin n, ∀ a : G,
      run step s (fun _ => v a) (i.val+1) = run step s (fun _ => v b) (i.val+1))
    (w : ℕ → G) (t : ℕ) (ht : t ≤ n) :
    run step s (fun k => v (w k)) t = run step s (fun _ => v b) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have prev : run step s (fun _ => v (w t)) t = run step s (fun _ => v b) t := by
      cases t with
      | zero => rfl
      | succ j => exact h ⟨j, by omega⟩ (w (j+1))
    change step t _ (v (w t)) = _
    rw [ih (by omega), ← prev]
    exact h ⟨t, ht⟩ (w t)

theorem mean_bound {ι : Type} (I : Finset ι) (hp : 0 < I.card)
    (y : ι → ℂ) (z : ℂ) :
    (I.card : ℝ) * ‖z - (∑ i ∈ I, y i) / I.card‖ ^ 2 ≤
      ∑ i ∈ I, ‖z - y i‖ ^ 2 := by
  have h : (I.card : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have he : ∑ i ∈ I, (z - y i) =
      (I.card : ℂ) * (z - (∑ i ∈ I, y i) / I.card) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sub, mul_div_cancel₀ _ h]
  have a := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le I (fun i => z - y i)) 2).trans
    (sq_sum_le_card_mul_sum_sq (s := I) (f := fun i => ‖z - y i‖))
  rw [he, norm_mul, Complex.norm_natCast, mul_pow, sq (I.card : ℝ), mul_assoc] at a
  exact le_of_mul_le_mul_left a (by exact_mod_cast hp : (0 : ℝ) < I.card)

variable [Fintype G] [Nonempty G]

/-- A single center works simultaneously for every tested frequency.
The observed times I can exclude the transient. -/
theorem center (I : Finset ℕ) (hi : 0 < I.card)
    (f : Z → ℂ) (perm : Z → ℕ → Equiv.Perm G)
    (y : ℕ → G → ℂ) (B : ℝ)
    (gain : ∀ z a, ∑ t ∈ I, ‖f z - y t (perm z t a)‖ ^ 2 ≤ B) :
    ∃ c : ℂ, ∀ z, (I.card : ℝ) * ‖f z - c‖ ^ 2 ≤ B := by
  let J := I ×ˢ (univ : Finset G)
  have hj : J.card = I.card * Fintype.card G := by simp [J]
  have pg := Fintype.card_pos (α := G)
  let u : ℕ × G → ℂ := fun p => y p.1 p.2
  refine ⟨(∑ p ∈ J, u p) / J.card, fun z => ?_⟩
  have a := mean_bound J (by rw [hj]; exact Nat.mul_pos hi pg) u (f z)
  have hsum : ∑ p ∈ J, ‖f z - u p‖ ^ 2 ≤ (Fintype.card G : ℝ) * B := by
    rw [sum_product]
    calc
      _ = ∑ t ∈ I, ∑ a : G, ‖f z - y t (perm z t a)‖ ^ 2 := by
        refine sum_congr rfl fun t _ => ?_
        exact (Equiv.sum_comp (perm z t) (fun a => ‖f z - y t a‖ ^ 2)).symm
      _ ≤ _ := by
        rw [sum_comm]
        simpa using sum_le_sum (s := (univ : Finset G)) (fun a _ => gain z a)
  have q := a.trans hsum
  apply le_of_mul_le_mul_left _ (by exact_mod_cast pg : (0 : ℝ) < Fintype.card G)
  rw [← mul_assoc, mul_comm (Fintype.card G : ℝ), ← Nat.cast_mul, ← hj]
  exact q


variable [NormedAddCommGroup X] [InnerProductSpace ℂ X]

theorem projection (v y : X) (a : ℂ) (hv : ‖v‖ = 1) :
    ‖a - inner ℂ v y‖ ^ 2 ≤ ‖a • v - y‖ ^ 2 := by
  have h := norm_inner_le_norm (𝕜 := ℂ) v (a • v - y)
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hv] at h
  simp at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- The state at the entrance to block t is the state after t transitions.
No regularity of the decoder is required. -/
theorem orbit_center (step : ℕ → S → X → S) (s : S) (out : ℕ → S → X → X)
    (v : G → X) (hv : ∀ a, ‖v a‖ = 1) (b : G)
    (n : ℕ) (h : ∀ i : Fin n, ∀ a : G,
      run step s (fun _ => v a) (i.val+1) = run step s (fun _ => v b) (i.val+1))
    (I : Finset ℕ) (hi : 0 < I.card) (hn : ∀ t ∈ I, t ≤ n)
    (f : Z → ℂ) (perm : Z → ℕ → Equiv.Perm G) (B : ℝ)
    (gain : ∀ z a, ∑ t ∈ I, ‖f z • v (perm z t a) -
      out t (run step s (fun k => v (perm z k a)) t) (v (perm z t a))‖ ^ 2 ≤ B) :
    ∃ c : ℂ, ∀ z, (I.card : ℝ) * ‖f z - c‖ ^ 2 ≤ B := by
  apply center I hi f perm (fun t a =>
    inner ℂ (v a) (out t (run step s (fun _ => v b) t) (v a))) B
  intro z a
  refine le_trans (sum_le_sum fun t ht => ?_) (gain z a)
  rw [words step s v b n h (fun k => perm z k a) t (hn t ht)]
  exact projection _ _ _ (hv _)

open Module

/-- Explicit topological premise for the chosen action on X. -/
def Coincidence (S : Type) [NormedAddCommGroup S] (n : ℕ)
    (act : G → X → X) (b : G) : Prop :=
  ∀ E : X → Fin n → S, Continuous E →
    ∃ x : X, ‖x‖ = 1 ∧ ∀ a, E (act a x) = E (act b x)

/-- Finite obstruction with an arbitrary tested frequency set and a uniform
squared-error budget. For T blocks take n = T-1 and I = [L,T). -/
theorem obstruction (step : ℕ → S → X → S) (s : S) (out : ℕ → S → X → X)
    (act : G → X → X) (ha : ∀ a x, ‖act a x‖ = ‖x‖) (b : G)
    (n K : ℕ) (collapse : K < finrank ℂ X → ∃ x : X, ‖x‖ = 1 ∧
      ∀ i : Fin n, ∀ a, run step s (fun _ => act a x) (i.val+1) =
        run step s (fun _ => act b x) (i.val+1))
    (I : Finset ℕ) (hi : 0 < I.card) (hn : ∀ t ∈ I, t ≤ n)
    (f : Z → ℂ) (perm : Z → ℕ → Equiv.Perm G) (B : ℝ)
    (gap : ∀ c : ℂ, ∃ z, B < (I.card : ℝ) * ‖f z - c‖ ^ 2)
    (gain : ∀ x : X, ‖x‖ = 1 → ∀ z a, ∑ t ∈ I, ‖f z • act (perm z t a) x -
      out t (run step s (fun k => act (perm z k a) x) t) (act (perm z t a) x)‖ ^ 2 ≤ B) :
    finrank ℂ X ≤ K := by
  by_contra! lt
  obtain ⟨x, hx, he⟩ := collapse lt
  obtain ⟨c, hc⟩ := orbit_center step s out (fun a => act a x)
    (fun a => (ha a x).trans hx) b n he
    I hi hn f perm B (gain x hx)
  obtain ⟨z,hz⟩ := gap c
  exact (hz.not_ge (hc z))

#print axioms obstruction


section Filter
variable {A : Type} [CommGroup A]
def response (χ : A →* ℂ) (h : ℕ → ℂ) (L : ℕ) (z : A) :=
  ∑ k ∈ range (L+1), h k * χ (z ^ k)

def tone (z a : A) (t : ℕ) := a * (z ^ t)⁻¹

def filtered (h : ℕ → ℂ) (L : ℕ) (w : ℕ → X) (t : ℕ) :=
  ∑ k ∈ range (L+1), h k • w (t-k)

theorem tone_output (χ : A →* ℂ) (h : ℕ → ℂ) (L : ℕ) (z a : A)
    (x : X) (t : ℕ) (ht : L ≤ t) :
    filtered h L (fun k => χ (tone z a k) • x) t =
      response χ h L z • (χ (tone z a t) • x) := by
  unfold filtered response
  rw [sum_smul]
  refine sum_congr rfl fun k hk => ?_
  have hkt : k ≤ t := by simp at hk; omega
  have hid : tone z a (t-k) = z^k * tone z a t := by
    unfold tone
    rw [pow_sub z hkt]
    simp only [mul_inv_rev, inv_inv]
    ac_rfl
  simp only [hid, map_mul, smul_smul, mul_assoc]

/-- A gain bound on all unit block inputs, restricted to the complete windows. -/
def Budget (step : ℕ → S → X → S) (s : S) (out : ℕ → S → X → X)
    (h : ℕ → ℂ) (L n : ℕ) (B : ℝ) : Prop :=
  ∀ w : ℕ → X, (∀ k ≤ n, ‖w k‖ = 1) →
    ∑ t ∈ Icc L n, ‖filtered h L w t - out t (run step s w t) (w t)‖ ^ 2 ≤ B

variable [Fintype A]

theorem block_lower (step : ℕ → S → X → S) (s : S) (out : ℕ → S → X → X)
    (χ : A →* ℂ) (hc : ∀ a, ‖χ a‖ = 1) (h : ℕ → ℂ) (L n : ℕ) (hl : L ≤ n)
    (K : ℕ) (collapse : K < finrank ℂ X → ∃ x : X, ‖x‖ = 1 ∧
      ∀ i : Fin n, ∀ a, run step s (fun _ => χ a • x) (i.val+1) =
        run step s (fun _ => χ 1 • x) (i.val+1))
    (B : ℝ) (gap : ∀ c : ℂ, ∃ z, B < ((n+1-L : ℕ) : ℝ) * ‖response χ h L z - c‖ ^ 2)
    (gain : Budget step s out h L n B) :
    finrank ℂ X ≤ K := by
  have card : (Icc L n).card = n+1-L := Nat.card_Icc L n
  apply obstruction step s out (fun a x => χ a • x)
    (by intro a x; rw [norm_smul, hc, one_mul]) 1 n K collapse (Icc L n)
    (by rw [card]; omega) (fun _ ht => (mem_Icc.mp ht).2) (response χ h L)
    (fun z t => Equiv.mulRight ((z^t)⁻¹)) B (by rw [card]; exact gap)
  intro x hx z a
  refine le_trans (sum_le_sum fun t ht => ?_)
    (gain (fun k => χ (tone z a k) • x) (by intro k _; rw [norm_smul, hc, hx, one_mul]))
  rw [tone_output χ h L z a x t (mem_Icc.mp ht).1]
  exact le_rfl

variable [NormedAddCommGroup S] [NormedSpace ℂ S]
variable (step : ℕ → S → X → S) (s : S) (out : ℕ → S → X → X)
    (χ : A →* ℂ) (hc : ∀ a, ‖χ a‖ = 1) (h : ℕ → ℂ) (L n : ℕ) (hl : L ≤ n)
    (B : ℝ) (gap : ∀ c : ℂ, ∃ z, B < ((n+1-L : ℕ) : ℝ) * ‖response χ h L z - c‖ ^ 2)
    (gain : Budget step s out h L n B)

include hc hl gap gain

theorem finite_lower
    (topology : n * (Fintype.card A - 1) * finrank ℂ S < finrank ℂ X →
      Coincidence S n (fun a (x : X) => χ a • x) 1)
    (cont : ∀ i : Fin n, Continuous (fun x => run step s (fun _ => x) (i.val+1))) :
    finrank ℂ X ≤ n * (Fintype.card A - 1) * finrank ℂ S := by
  refine block_lower step s out χ hc h L n hl _ ?_ B gap gain
  intro lt
  obtain ⟨x,hx,he⟩ := topology lt
    (fun x i => run step s (fun _ => x) (i.val+1)) (continuous_pi cont)
  exact ⟨x,hx,fun i a => congrFun (he a) i⟩

/-- Only the encoder of the constant strings needs to be linear. -/
theorem linear_lower [FiniteDimensional ℂ X] [FiniteDimensional ℂ S]
    (E : X →ₗ[ℂ] (Fin n → S))
    (enc : ∀ x i, E x i = run step s (fun _ => x) (i.val+1)) :
    finrank ℂ X ≤ n * finrank ℂ S := by
  refine block_lower step s out χ hc h L n hl _ ?_ B gap gain
  intro lt
  have hdim : finrank ℂ (Fin n → S) < finrank ℂ X := by
    simpa [Module.finrank_pi_fintype] using lt
  obtain ⟨u,hu,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := E) hdim)
  have hzero : E u = 0 := hu
  refine ⟨_, norm_smul_inv_norm (𝕜 := ℂ) hne, ?_⟩
  intro i a
  rw [← enc, ← enc, map_smul, map_smul, hzero, smul_zero, smul_zero]
  simp [hzero]
end Filter

variable [NormedAddCommGroup S] [NormedSpace ℂ S]

theorem two_phase [FiniteDimensional ℂ X] [FiniteDimensional ℂ S]
    (bu : Forecast.RealAntipodes) (n : ℕ) (lt : n * finrank ℂ S < finrank ℂ X) :
    Coincidence S n (fun a : Bool => fun x : X => if a then -x else x) false := by
  intro E he
  have hdim : finrank ℂ (Fin n → S) < finrank ℂ X := by
    simpa [Module.finrank_pi_fintype] using lt
  obtain ⟨x,hx,eq⟩ := Forecast.complex_antipodes bu hdim E he
  refine ⟨x,hx,?_⟩
  intro a
  cases a
  · rfl
  · exact eq.symm

#print axioms linear_lower
#print axioms finite_lower
#print axioms two_phase

end
end Dilation
