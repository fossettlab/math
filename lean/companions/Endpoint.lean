import Nonstationary
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Expansion

def half (φ : ℝ → ℝ) (B : ℝ → ℂ) :=
  ∫ x in Ioi (0:ℝ), B x * oscillation (φ x)

/-- The phase includes H and 2π. Q is B/(2π i ψ') on its support.
The cancellation identity also allows zero continuation through the removed saddle. -/
structure Chain (H : ℝ) (φ : ℝ → ℝ) (B Q : ℕ → ℝ → ℂ) (N : ℕ) : Prop where
  start : φ 0 = 0
  integrable : ∀ j ≤ N, IntegrableOn (B j) (Ioi 0)
  speed : ∀ x ∈ Ici (0:ℝ), ∃ q : ℝ, HasDerivAt φ (H*q) x ∧
    ∀ j < N, Q j x * (Complex.I*q) = B j x
  step : ∀ j < N, ∀ x ∈ Ici (0:ℝ), HasDerivAt (Q j) (-B (j+1) x) x
  decay : ∀ j < N, Tendsto (fun x => Q j x * oscillation (φ x)) atTop (𝓝 0)

variable {H : ℝ} {φ : ℝ → ℝ} {B Q : ℕ → ℝ → ℂ} {N : ℕ}

lemma half_int {B₀ : ℝ → ℂ} (hi : IntegrableOn B₀ (Ioi (0:ℝ))) (hc : ContinuousOn φ (Ioi 0)) :
    IntegrableOn (fun x => B₀ x * oscillation (φ x)) (Ioi 0) := by
  have ho : ContinuousOn (fun x => oscillation (φ x)) (Ioi 0) := by
    unfold oscillation
    fun_prop
  apply hi.norm.mono' (hi.aestronglyMeasurable.mul (ho.aestronglyMeasurable measurableSet_Ioi))
  filter_upwards with x
  simp [osc_norm]

lemma Chain.identity (h : Chain H φ B Q N) {j : ℕ} (hj : j < N) :
    (H:ℂ) * half φ (B j) = -Q j 0 + half φ (B (j+1)) := by
  have hc : ContinuousOn φ (Ioi 0) := by
    intro x hx
    obtain ⟨q,hq,_⟩ := h.speed x (mem_Ici.mpr (mem_Ioi.mp hx).le)
    exact hq.continuousAt.continuousWithinAt
  let F := fun x => Q j x * oscillation (φ x)
  let G := fun x => (H:ℂ) * (B j x * oscillation (φ x)) -
    B (j+1) x * oscillation (φ x)
  have hd : ∀ x ∈ Ici (0:ℝ), HasDerivAt F (G x) x := by
    intro x hx
    obtain ⟨q,hq,e⟩ := h.speed x hx
    convert (h.step j hj x hx).mul (osc_deriv hq) using 1 <;> try rfl
    unfold G
    rw [← e j hj]
    push_cast
    ring
  have i := (half_int (h.integrable j hj.le) hc).const_mul (H:ℂ)
  have k := half_int (h.integrable _ hj) hc
  have eq := integral_Ioi_of_hasDerivAt_of_tendsto' hd (i.sub k) (h.decay j hj)
  unfold G F at eq
  rw [integral_sub i k,integral_const_mul,h.start] at eq
  simp only [oscillation,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,zero_sub] at eq
  exact sub_eq_iff_eq_add.mp eq

theorem Chain.expand (h : Chain H φ B Q N) (pos : 0 < H) :
    half φ (B 0) = -(∑ j ∈ Finset.range N, Q j 0 / (H:ℂ)^(j+1)) +
      half φ (B N) / (H:ℂ)^N := by
  have nz : (H:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  let t := fun j => half φ (B j) / (H:ℂ)^j
  have e : ∑ j ∈ Finset.range N, Q j 0 / (H:ℂ)^(j+1) = t N - t 0 := by
    rw [← Finset.sum_range_sub t]
    apply Finset.sum_congr rfl
    intro j hj
    have id := h.identity (Finset.mem_range.mp hj)
    unfold t
    rw [pow_succ,show half φ (B (j+1)) = H * half φ (B j) + Q j 0 by linear_combination -id]
    field_simp
    ring
  rw [e]
  unfold t
  simp

end Expansion
end Chirp
#print axioms Chirp.Expansion.Chain.expand
