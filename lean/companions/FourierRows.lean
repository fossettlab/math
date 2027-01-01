import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

open Module Finset AddChar ZMod
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Chirp
variable {N : ℕ} [NeZero N]

def tone (j : ZMod N) : EuclideanSpace ℂ (ZMod N) :=
  WithLp.toLp 2 fun n => (Real.sqrt N : ℂ)⁻¹ * stdAddChar (j*n)

lemma conj_char (z : ZMod N) : conj (stdAddChar z) = stdAddChar (-z) := by
  rw [stdAddChar_apply, stdAddChar_apply, ← Circle.coe_inv_eq_conj, map_neg_eq_inv]

theorem tones : Orthonormal ℂ (tone (N := N)) := by
  rw [orthonormal_iff_ite]
  intro i j
  have he (t : ZMod N) : ∑ n, stdAddChar (t*n) = if t=0 then (N:ℂ) else 0 := by
    split_ifs with h
    · simp [h, ZMod.card]
    · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N h)
  rw [PiLp.inner_apply]
  have term (n : ZMod N) : ⟪tone i n,tone j n⟫_ℂ =
      (N:ℂ)⁻¹ * stdAddChar ((j-i)*n) := by
    simp only [tone, WithLp.ofLp_toLp, RCLike.inner_apply, map_mul, map_inv₀,
      Complex.conj_ofReal, conj_char, add_mul, neg_mul, sub_eq_add_neg, map_add_eq_mul]
    have sq : (Real.sqrt N : ℂ)^2 = (N:ℂ) := by
      exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N)
    rw [← sq, ← inv_pow]
    ring
  simp_rw [term]
  rw [← Finset.mul_sum, he]
  by_cases h : i=j
  · simp [h, NeZero.ne N]
  · simp [h, sub_eq_zero, Ne.symm h]

/-- A window cut from a single carrier, in absolute lattice coordinates. -/
def packet (a : ℤ) (j : ZMod N) (n : ℤ) :=
  if a ≤ n ∧ n < a+N then tone j (n : ZMod N) else 0

def boundary (a : ℤ) (N K : ℕ) :=
  Ico (a-(K:ℤ)) (a+K) ∪ Ico (a+N-K) (a+N+K)

theorem boundary_size (a : ℤ) (N K : ℕ) : (boundary a N K).card ≤ 4*K := by
  unfold boundary
  apply (card_union_le _ _).trans
  rw [Int.card_Ico, Int.card_Ico]
  omega

def symbolAt (K : ℕ) (b : ℤ → ℂ) (j : ZMod N) :=
  ∑ l ∈ Icc (-(K:ℤ)) (K:ℤ), b l * stdAddChar (j * (-l : ZMod N))

def defectAt (a : ℤ) (K : ℕ) (b : ℤ → ℂ) (j : ZMod N) (n : ℤ) :=
  (∑ l ∈ Icc (-(K:ℤ)) (K:ℤ), b l * packet a j (n-l)) -
    symbolAt K b j * packet a j n

lemma off_boundary (a : ℤ) (K : ℕ) (b : ℤ → ℂ) (j : ZMod N)
    (n : ℤ) (hn : n ∉ boundary a N K) : defectAt a K b j n = 0 := by
  simp only [boundary, mem_union, mem_Ico] at hn
  unfold defectAt symbolAt
  rw [sub_eq_zero, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l hl
  rw [mem_Icc] at hl
  by_cases h : a ≤ n ∧ n < a+N
  · have h' : a ≤ n-l ∧ n-l < a+N := by omega
    rw [packet, packet, if_pos h', if_pos h]
    simp only [tone, WithLp.ofLp_toLp, Int.cast_add, Int.cast_neg,
      sub_eq_add_neg, mul_add, map_add_eq_mul]
    ring
  · have h' : ¬(a ≤ n-l ∧ n-l < a+N) := by omega
    simp [packet,h,h']

/-- All retained frequencies at once, including rows outside the interval. -/
def edits (a : ℤ) (K : ℕ) (b : ℤ → ℂ) (J : Finset (ZMod N)) :
    (J → ℂ) →ₗ[ℂ] (ℤ → ℂ) where
  toFun x n := ∑ j : J, x j * defectAt a K b j.val n
  map_add' x y := by ext n; simp [add_mul,sum_add_distrib]
  map_smul' c x := by ext n; simp [mul_sum,mul_assoc]

theorem edit_rank (a : ℤ) (K : ℕ) (b : ℤ → ℂ) (J : Finset (ZMod N)) :
    finrank ℂ (edits a K b J).range ≤ 4*K := by
  let S := boundary a N K
  let T : (edits a K b J).range →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun y n => y.val n.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨_,x,rfl⟩ h
    apply Subtype.ext
    funext n
    by_cases hn : n ∈ S
    · exact congrFun h ⟨n,hn⟩
    · change ∑ j : J, x j * defectAt a K b j.val n = 0
      simp [off_boundary a K b _ n hn]
  have h := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi, Fintype.card_coe] at h
  exact h.trans (boundary_size _ _ _)

end Chirp
#print axioms Chirp.tones
#print axioms Chirp.edit_rank
