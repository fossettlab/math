import Stationary
import Threshold

namespace Dilation
open Finset Stationary
open scoped ComplexConjugate
noncomputable section

/-- Finite input of length N. The coefficient at t includes every
input i and tap k whose physical delay carries i to t. -/
def sample (d N L : ℕ) (h x : ℕ → ℂ) (t : ℕ) :=
  ∑ k ∈ range (L+1), ∑ i ∈ range N, if t = i+d*k then h k * x i else 0

def input (N : ℕ) (x : ℕ → ℂ) (i : ℕ) := if i < N then x i else 0

theorem transform (d N L M : ℕ) (h x : ℕ → ℂ) (hm : N+d*L ≤ M) (z : ℂ) :
    poly M (sample d N L h x) z = curve h L (z^d) * poly M (input N x) z := by
  have tx : poly M (input N x) z = poly N x z := by
    unfold poly
    rw [← sum_subset (range_mono (by omega : N ≤ M))
      (show ∀ i ∈ range M, i ∉ range N → input N x i * z^i = 0 by
        intro i _ hi; simp [input, show ¬i < N from mt mem_range.mpr hi])]
    exact sum_congr rfl fun i hi => by simp [input,mem_range.mp hi]
  rw [tx]
  unfold poly sample curve
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hle := Nat.mul_le_mul_left d (Nat.le_of_lt_succ (mem_range.mp hk))
  have hmem : i+d*k ∈ range M := mem_range.mpr (by have := mem_range.mp hi; omega)
  rw [sum_eq_single_of_mem (i+d*k) hmem]
  · rw [if_pos rfl, pow_add, pow_mul]; ring
  · intro t _ ht
    rw [if_neg ht, zero_mul]

theorem energy {M : ℕ} {ω : ℂ} (hw : IsPrimitiveRoot ω M) (x : ℕ → ℂ) :
    ∑ t ∈ range M, ‖poly M x (ω^t)‖^2 = (∑ i ∈ range M, ‖x i‖^2) * M := by
  apply Complex.ofReal_injective
  have a := average hw x x (z := 1) norm_one
  simp only [one_mul, Complex.mul_conj'] at a
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_sum, sum_mul]
  simp only [Complex.ofReal_pow]
  exact a

/-- Direct multiplier c at and above the enclosing radius.
M may extend arbitrarily far past the final delayed output. -/
theorem direct (d N L M : ℕ) (h x : ℕ → ℂ) (hm : N+d*L ≤ M) (pos : 0 < M)
    (τ : ℝ) (c : ℂ) (disk : ∀ w : ℂ, ‖w‖ = 1 → ‖curve h L w - c‖ ≤ τ) :
    ∑ t ∈ range M, ‖sample d N L h x t - c * input N x t‖^2 ≤
      τ^2 * ∑ i ∈ range N, ‖x i‖^2 := by
  let y := fun t => sample d N L h x t - c * input N x t
  have ht (z : ℂ) : poly M y z = (curve h L (z^d) - c) * poly M (input N x) z := by
    rw [sub_mul, ← transform d N L M h x hm]
    simp only [poly, y, sub_mul, sum_sub_distrib, mul_sum, mul_assoc]
  have pad : ∑ i ∈ range M, ‖input N x i‖^2 = ∑ i ∈ range N, ‖x i‖^2 := by
    rw [← sum_subset (range_mono (by omega : N ≤ M))
      (show ∀ i ∈ range M, i ∉ range N → ‖input N x i‖^2 = 0 by
        intro i _ hi; simp [input, show ¬i < N from mt mem_range.mpr hi])]
    exact sum_congr rfl fun i hi => by simp [input,mem_range.mp hi]
  let ω := Complex.exp (2 * ↑Real.pi * Complex.I / M)
  have hw : IsPrimitiveRoot ω M := Complex.isPrimitiveRoot_exp M pos.ne'
  change ∑ t ∈ range M, ‖y t‖^2 ≤ _
  apply le_of_mul_le_mul_right _ (by exact_mod_cast pos : (0:ℝ) < M)
  rw [← energy hw y, ← pad, mul_assoc, ← energy hw (input N x), mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [ht, norm_mul, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact pow_le_pow_left₀ (norm_nonneg _) (disk _ (by simp [norm_pow, hw.norm'_eq_one pos.ne'])) _

/-- Arbitrary time-dependent scalar maps with no internal state. -/
def Memoryless (d L : ℕ) (h : ℕ → ℂ) (τ : ℝ) (out : ℕ → ℂ → ℂ) : Prop :=
  ∀ (N M : ℕ) (x : ℕ → ℂ), N+d*L ≤ M → 0 < M →
    ∑ t ∈ range M, ‖sample d N L h x t - out t (input N x t)‖^2 ≤
      τ^2 * ∑ i ∈ range N, ‖x i‖^2

theorem restrict_residue (d L : ℕ) (hd : 0 < d) (h : ℕ → ℂ) (τ : ℝ)
    (out : ℕ → ℂ → ℂ) (good : Memoryless d L h τ out) :
    Within (fun _ _ _ => ()) () (fun t _ x => out (d*t) x) h L τ := by
  intro n hn w hw
  let N := d*(n+1)
  let M := N+d*L
  let x : ℕ → ℂ := fun i => if d ∣ i then w (i/d) else 0
  have eq (t : ℕ) : x (d*t) = w t := by
    simp [x, Nat.mul_div_cancel_left _ hd]
  have mem (t : ℕ) (ht : t ≤ n) : d*t < N := Nat.mul_lt_mul_of_pos_left (by omega) hd
  have inj : Function.Injective (fun t => d*t) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hd he
  have energy_x : ∑ i ∈ range N, ‖x i‖^2 = (n+1:ℝ) := by
    have sub : (range (n+1)).image (fun t => d*t) ⊆ range N := by
      intro i hi
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (mem t (Nat.le_of_lt_succ (mem_range.mp ht)))
    rw [← sum_subset sub, sum_image inj.injOn]
    · calc
        _ = ∑ _t ∈ range (n+1), (1:ℝ) := by
          refine sum_congr rfl fun t ht => ?_
          rw [eq, hw t (Nat.le_of_lt_succ (mem_range.mp ht)), one_pow]
        _ = _ := by simp
    intro i hi ho
    have nd : ¬ d ∣ i := by
      rintro ⟨t,rfl⟩
      have lt : d*t < d*(n+1) := mem_range.mp hi
      exact ho (mem_image.mpr ⟨t,mem_range.mpr (lt_of_mul_lt_mul_left' lt),rfl⟩)
    simp [x,nd]
  have conv (t : ℕ) (ht : t ∈ Icc L n) :
      sample d N L h x (d*t) = filtered h L w t := by
    obtain ⟨l,r⟩ := mem_Icc.mp ht
    unfold sample filtered
    refine sum_congr rfl fun k hk => ?_
    have kle : k ≤ t := by have := mem_range.mp hk; omega
    have add : d*t = d*(t-k)+d*k := by rw [← Nat.left_distrib, Nat.sub_add_cancel kle]
    rw [sum_eq_single_of_mem (d*(t-k)) (mem_range.mpr (mem _ (by omega)))]
    · rw [if_pos add, eq, smul_eq_mul]
    intro i _ ne
    exact if_neg (by omega)
  have sub : (Icc L n).image (fun t => d*t) ⊆ range M := by
    intro i hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr ((mem t (mem_Icc.mp ht).2).trans_le (Nat.le_add_right _ _))
  have a := good N M x le_rfl (by unfold M N; positivity)
  rw [energy_x,mul_comm] at a
  have bound := (sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => sq_nonneg
    ‖sample d N L h x t - out t (input N x t)‖)).trans a
  rw [sum_image inj.injOn] at bound
  refine le_trans (le_of_eq (sum_congr rfl fun t ht => ?_)) bound
  rw [conv t ht, input, if_pos (mem t (mem_Icc.mp ht).2), eq]

/-- Sharp zero-state threshold when the curve has enclosing radius R.
The premises are the lower and upper defining properties of that radius. -/
theorem zero_iff (d L : ℕ) (hd : 0 < d) (h : ℕ → ℂ) (τ R : ℝ) (ht : 0 ≤ τ)
    (lo : RadiusLower h L R)
    (hi : ∃ c : ℂ, ∀ w : ℂ, ‖w‖ = 1 → ‖curve h L w - c‖ ≤ R) :
    (∃ out, Memoryless d L h τ out) ↔ R ≤ τ := by
  constructor
  · rintro ⟨out,good⟩
    by_contra! strict
    exact no_memory h L R τ ht strict lo _ _ _ (restrict_residue d L hd h τ out good)
  · intro le
    obtain ⟨c,hc⟩ := hi
    exact ⟨fun _ x => c*x,fun N M x hm pos =>
      direct d N L M h x hm pos τ c (fun w hw => (hc w hw).trans le)⟩

#print axioms zero_iff
#print axioms direct
end
end Dilation
