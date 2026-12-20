import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Section 3. A path of length n+1 with shift S. -/
namespace Chirp
open Finset Filter Topology
noncomputable section

variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

def path (S : A) (d g : ℂ) := d • (1 : A) + g • S

def cofactor (S : A) (n : ℕ) (d g : ℂ) :=
  ∑ i ∈ range (n+1), ((-g) • S)^i * (algebraMap ℂ A d)^(n-i)

theorem inverse_formula (S : A) (n : ℕ) (nil : S^(n+1) = 0)
    (d g : ℂ) (hd : d ≠ 0) :
    let R := (d^(n+1))⁻¹ • cofactor S n d g
    path S d g * R = 1 ∧ R * path S d g = 1 := by
  have hc : Commute ((-g) • S) (algebraMap ℂ A d) :=
    (Algebra.commutes d _).symm
  have left := hc.mul_neg_geom_sum₂ (n+1)
  have right := hc.geom_sum₂_mul (n+1)
  have e : algebraMap ℂ A d - (-g) • S = path S d g := by
    simp [path, Algebra.algebraMap_eq_smul_one]
  rw [e, smul_pow, nil, smul_zero, sub_zero, ← map_pow] at left
  have r : cofactor S n d g * path S d g = algebraMap ℂ A (d^(n+1)) := by
    rw [← e, ← neg_sub (_ • S), mul_neg]
    unfold cofactor
    simp only [Nat.add_sub_cancel] at right
    rw [right, smul_pow, nil, smul_zero, zero_sub, neg_neg, map_pow]
  change path S d g * cofactor S n d g = _ at left
  dsimp only
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, left, r,
    Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hd), one_smul]
  exact ⟨rfl,rfl⟩

theorem cofactor_limit (S : A) (n : ℕ) (d g : ℕ → ℂ) (G : ℂ)
    (hd : Tendsto d atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 G)) :
    Tendsto (fun H => cofactor S n (d H) (g H)) atTop (𝓝 ((-G)^n • S^n)) := by
  have cont : Continuous (fun p : ℂ × ℂ => cofactor S n p.1 p.2) := by
    simp only [cofactor, Algebra.algebraMap_eq_smul_one]
    fun_prop
  have ev : cofactor S n 0 G = (-G)^n • S^n := by
    unfold cofactor
    rw [sum_range_succ, sum_eq_zero, zero_add]
    · rw [Nat.sub_self, pow_zero, mul_one, smul_pow]
    intro i hi
    rw [map_zero, zero_pow (by have := mem_range.mp hi; omega : n-i ≠ 0), mul_zero]
  rw [← ev]
  simpa only [Function.comp_def] using (cont.tendsto (0,G)).comp (hd.prodMk_nhds hg)

/-- Reciprocal inverse norm at the critical scale. For the truncated
unit shift the final surviving power has norm one. -/
theorem weak_limit (S : A) (n : ℕ) (last : ‖S^n‖ = 1)
    (d g ε : ℕ → ℂ) (D G : ℂ) (hG : G ≠ 0)
    (hd : Tendsto d atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 G))
    (hD : Tendsto (fun H => d H / ε H) atTop (𝓝 D)) :
    Tendsto (fun H => ‖(d H ^ (n+1))⁻¹ • cofactor S n (d H) (g H)‖⁻¹ /
      ‖ε H‖^(n+1)) atTop (𝓝 (‖D‖^(n+1) / ‖G‖^n)) := by
  have h := (cofactor_limit S n d g G hd hg).norm
  rw [norm_smul, norm_pow, norm_neg, last, mul_one] at h
  have r := (hD.norm.pow (n+1)).div h (pow_ne_zero _ (norm_ne_zero_iff.mpr hG))
  refine r.congr' (Eventually.of_forall fun i => ?_)
  simp only [Pi.div_apply, norm_smul, norm_inv, norm_pow, norm_div, div_pow]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem inverse_limit (S : A) (n : ℕ) (nil : S^(n+1) = 0) (last : ‖S^n‖ = 1)
    (d g ε : ℕ → ℂ) (D G : ℂ) (hG : G ≠ 0)
    (nz : ∀ᶠ H in atTop, d H ≠ 0)
    (hd : Tendsto d atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 G))
    (hD : Tendsto (fun H => d H / ε H) atTop (𝓝 D)) :
    Tendsto (fun H => ‖Ring.inverse (path S (d H) (g H))‖⁻¹ /
      ‖ε H‖^(n+1)) atTop (𝓝 (‖D‖^(n+1) / ‖G‖^n)) := by
  apply (weak_limit S n last d g ε D G hG hd hg hD).congr'
  filter_upwards [nz] with H h
  obtain ⟨hl,hr⟩ := inverse_formula S n nil (d H) (g H) h
  let u : Aˣ := ⟨path S (d H) (g H), _, hl,hr⟩
  have eq := Ring.inverse_unit u
  change Ring.inverse (path S (d H) (g H)) =
    (d H ^ (n+1))⁻¹ • cofactor S n (d H) (g H) at eq
  rw [eq]

/-- Bottom-up elimination leaves just the first row. -/
theorem residual (d g c : ℂ) (hg : g ≠ 0) (n : ℕ) :
    let v := fun i : ℕ => (-d/g)^(n-i)
    v n = 1 ∧ (∀ i < n, g * v i + d * v (i+1) = 0) ∧
    d * v 0 + c * v n = c + (-1 : ℂ)^n * d^(n+1) / g^n := by
  dsimp only
  simp only [Nat.sub_self, Nat.sub_zero, pow_zero, mul_one, true_and]
  constructor
  · intro i hi
    rw [show n-i = n-(i+1)+1 by omega, pow_succ]
    field_simp
    ring
  · rw [div_pow, ← neg_one_mul d, mul_pow, pow_succ d]
    ring

/-- The coefficient from equation (5) cancels the entire leading residual
even with varying diagonal and shift multipliers. -/
theorem cancellation (n : ℕ) (d g ε : ℕ → ℂ) (D G : ℂ) (hG : G ≠ 0)
    (hg : Tendsto g atTop (𝓝 G))
    (hD : Tendsto (fun H => d H / ε H) atTop (𝓝 D))
    (nz : ∀ᶠ H in atTop, ε H ≠ 0) :
    let c := -((-1:ℂ)^n * D^(n+1) / G^n)
    Tendsto (fun H => (d H * (-d H / g H)^n + ε H^(n+1)*c) /
      ε H^(n+1)) atTop (𝓝 0) := by
  intro c
  have a := ((tendsto_const_nhds (x := (-1:ℂ)^n)).mul (hD.pow (n+1))).div
    (hg.pow n) (pow_ne_zero _ hG)
  have b := a.add (tendsto_const_nhds (x := c))
  rw [show (-1:ℂ)^n * D^(n+1) / G^n + c = 0 from add_neg_cancel _] at b
  apply b.congr'
  filter_upwards [nz] with H h
  simp only [Pi.div_apply]
  rw [add_div, mul_div_cancel_left₀ _ (pow_ne_zero _ h)]
  rw [div_pow, div_pow, show -d H = (-1:ℂ) * d H by ring, mul_pow]
  ring

#print axioms cancellation
#print axioms inverse_formula
#print axioms inverse_limit
#print axioms residual
end
end Chirp
