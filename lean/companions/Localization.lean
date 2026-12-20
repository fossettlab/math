import SmoothFactor
import Nonstationary

open Finset Module
noncomputable section
namespace Chirp

lemma energy (x : Lattice) : HasSum (fun n => ‖x n‖^2) (‖x‖^2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) x

theorem exterior_column {H C : ℝ} (hH : 1 ≤ H) {r : ℕ} (hr : 0 < r)
    (s : ℤ) (y : Lattice)
    (decay : ∀ n : ℤ, ‖y n‖ ≤ C / (H+|((n-s:ℤ):ℝ)|)^r) :
    ‖y‖^2 ≤ 4*C^2/H^(2*r-1) := by
  let F := fun t : ℤ => ‖y (t+s)‖^2
  have h (t : ℤ) : F t ≤ C^2/(H+|(t:ℝ)|)^(2*r-1+1) := by
    have g := decay (t+s)
    rw [add_sub_cancel_right] at g
    apply (pow_le_pow_left₀ (norm_nonneg _) g 2).trans
    rw [div_pow, ← pow_mul, Nat.sub_add_cancel (by omega : 1 ≤ 2*r), Nat.mul_comm r]
  obtain ⟨_,le⟩ := lattice_bound hH (sq_nonneg C) (by omega : 0 < 2*r-1) F
    (fun _ => sq_nonneg _) h
  have eq := (Equiv.addRight s).tsum_eq (fun n => ‖y n‖^2)
  rw [(energy y).tsum_eq] at eq
  exact eq.ge.trans le

theorem exterior_sum {H C : ℝ} (hH : 1 ≤ H) (hc : 0 ≤ C) {r : ℕ}
    (S : Finset ℤ) (size : (S.card:ℝ) ≤ H)
    (A : ℤ → Lattice) (x : Lattice)
    (decay : ∀ s ∈ S, ∀ n : ℤ, ‖A s n‖ ≤ C / (H+|((n-s:ℤ):ℝ)|)^(r+1)) :
    ‖∑ s ∈ S, x s • A s‖ ≤ 2*C/H^r * ‖x‖ := by
  have hh : 0 < H := by linarith
  have col : ∑ s ∈ S, ‖A s‖^2 ≤ (2*C/H^r)^2 := by
    apply (sum_le_sum (s := S) (fun s hs =>
      exterior_column hH (Nat.succ_pos r) s (A s) (decay s hs))).trans
    rw [sum_const,nsmul_eq_mul, show 2*(r+1)-1 = 2*r+1 by omega]
    apply (mul_le_mul_of_nonneg_right size (by positivity)).trans
    rw [pow_succ H, Nat.mul_comm 2 r,pow_mul,div_pow]
    field_simp
    ring_nf; exact le_rfl
  have en : ∑ s ∈ S, ‖x s‖^2 ≤ ‖x‖^2 := by
    rw [← (energy x).tsum_eq]
    exact (energy x).summable.sum_le_tsum S fun _ _ => sq_nonneg _
  apply (norm_sum_le _ _).trans
  simp_rw [norm_smul]
  have g := (sum_mul_sq_le_sq_mul_sq S (fun s => ‖x s‖) (fun s => ‖A s‖)).trans
    (mul_le_mul en col (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  rw [← mul_pow, mul_comm ‖x‖] at g
  exact le_of_not_gt fun e => (not_lt.mpr g) (pow_lt_pow_left₀ e (by positivity) (by decide))

variable {N : ℕ} [NeZero N] {J : Finset (ZMod N)}

def impulse (n : ℤ) : Lattice := lp.single 2 n 1

def column (b : ℤ → ℂ) (s : ℤ) : Lattice := ∑' l, b l • impulse (s+l)

lemma shifted (a l : ℤ) (x : Amplitudes J) :
    synth a l x = ∑ s ∈ Ico a (a+N), synth a 0 x s • impulse (s+l) := by
  apply lp.ext
  funext n
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    impulse, lp.single_apply, Pi.single_apply, smul_eq_mul]
  simp only [show ∀ i : ℤ, n = i+l ↔ n-l = i by intro i; omega,
    mul_ite,mul_one,mul_zero,sum_ite_eq,mem_Ico]
  simp only [synth,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,carrier_at]
  split
  · rw [show n-l-(0:ℤ) = n-l by omega]
  next h => simp [packet,h]

theorem conv_columns (a : ℤ) (b : ℤ → ℂ) (hb : Summable fun l => ‖b l‖)
    (x : Amplitudes J) :
    convPacket a b x = ∑ s ∈ Ico a (a+N), synth a 0 x s • column b s := by
  have sm (s : ℤ) : Summable fun l => b l • impulse (s+l) := by
    apply Summable.of_norm_bounded hb
    intro l
    rw [norm_smul,impulse,lp.norm_single (by norm_num),norm_one,mul_one]
  let z (s l : ℤ) := synth a 0 x s • b l • impulse (s+l)
  have e (l : ℤ) : b l • synth a l x = ∑ s ∈ Ico a (a+N), z s l := by
    rw [shifted a l x,Finset.smul_sum]
    exact sum_congr rfl fun s _ => smul_comm _ _ _
  unfold convPacket
  simp_rw [e]
  rw [Summable.tsum_finsetSum (f := z) (fun s _ => (sm s).const_smul _)]
  exact sum_congr rfl (fun s _ => (sm s).tsum_const_smul _)

/-- Q is the exterior projection, T the transport. This version accepts any
pointwise kernel estimate and does not depend on the number of carriers. -/
theorem position_localization (a : ℤ) (d : C(AddCircle (1:ℝ),ℂ))
    {p K r : ℕ} (hp : 0 < p) (hk : 0 < K) {C : ℝ} (hc : 0 ≤ C)
    {f : ℕ → ℝ → ℂ} (jet : Jet (p+1) C f) (base : f 0 = fun t : ℝ => d t)
    (J : Finset (ZMod N)) (one : ∀ j : J, d (freq j.val) = 1)
    (T : Lattice →ₗᵢ[ℂ] Lattice) (Q : Lattice →ₗ[ℂ] Lattice)
    (contract : ∀ y, ‖Q y‖ ≤ ‖y‖) {H B : ℝ} (hH : 1 ≤ H) (hb : 0 ≤ B)
    (size : (N:ℝ) ≤ H)
    (decay : ∀ s ∈ Ico a (a+N), ∀ n : ℤ,
      ‖Q (T (column (fourierCoeff d) s)) n‖ ≤ B/(H+|((n-s:ℤ):ℝ)|)^(r+1)) :
    ∃ R : Amplitudes J →ₗ[ℂ] (ℤ → ℂ), finrank ℂ R.range ≤ 4*K ∧
      ∀ x, R x = 0 → ‖Q (T (synth a 0 x))‖ ≤
        (allowance K p C + 2*B/H^r) * ‖x‖ := by
  obtain ⟨R,rank,good⟩ := frequency_localization a d hp hk hc jet base J one T
  refine ⟨R,rank,fun x hx => ?_⟩
  have tail := smooth_tail hp hk hc jet
  rw [base,coeff_eq] at tail
  rw [add_mul]
  apply (norm_le_norm_sub_add _ (Q (T (convPacket a (fourierCoeff d) x)))).trans
  apply add_le_add
  · rw [← map_sub]; exact (contract _).trans (good x hx)
  · rw [conv_columns _ _ (restore tail.1),map_sum,map_sum]
    simp_rw [map_smul]
    have card : ((Ico a (a+(N:ℤ))).card:ℝ) ≤ H := by simpa [Int.card_Ico] using size
    have g := exterior_sum hH hb _ card _ (synth a 0 x) decay
    rw [synth_norm] at g
    exact g

end Chirp
#print axioms Chirp.exterior_column
#print axioms Chirp.exterior_sum
#print axioms Chirp.conv_columns
#print axioms Chirp.position_localization
