import QuadraticCut

open MeasureTheory Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
open Expansion

variable {H : ℕ}

/-- The reversed phase convention of Appendix A. For a physical lag d,
the convolution coefficient is at n = H-d. Keep exactly the prescribed
return lags, including the truncation at 2H. -/
def normalizedTap (α : ℝ) (k : ℕ) (c : ℝ → ℂ) (H d : ℕ) :=
  let n := (H:ℤ)-d
  (if 0 < d ∧ d ≤ H then
    oscillation (2*Real.pi*(H*quadratic α ((↑(H-d):ℝ)/H))) / Real.sqrt H else 0) +
  returnScale H k * (if keepLag H k n then lagCoeff (returnSymbol α k c H) n else 0)

theorem normalized_eq (α : ℝ) (k : ℕ) (c : ℝ → ℂ) (H d : ℕ) :
    normalizedTap α k c H d = modulation α H d * correctedTap α k c H d := by
  have ne : modulation α H d ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [modulation_unit]; exact one_ne_zero)
  simp only [normalizedTap,correctedTap,mul_add,mul_inv_cancel_left₀ ne]
  by_cases h : 0 < d ∧ d ≤ H
  · have e := modulation_tap α (H := H) (n := H-d) (by omega)
    rw [show H-(H-d) = d by omega] at e
    rw [if_pos h,e]
  rw [if_neg h,chirpTap,if_neg h,mul_zero]

/-- The two diagonal changes of coordinates on the physical cut. -/
def twist (α w : ℝ) (H : ℕ) : Window H →ₗᵢ[ℂ] Window H where
  toFun x := WithLp.toLp 2 fun i => phaseAt α w i * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' z x := by ext i; simp [mul_left_comm]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    simp [unit_phase]

lemma adjoint_twist (α w : ℝ) (x : Window H) (i : Fin (2*H)) :
    (LinearMap.adjoint (twist α w H).toLinearMap x) i = (phaseAt α w i)⁻¹ * x i := by
  suffices h : LinearMap.adjoint (twist α w H).toLinearMap x =
      (WithLp.toLp 2 fun j => (phaseAt α w j)⁻¹ * x j : Window H) by rw [h]
  apply ext_inner_left ℂ
  intro y
  rw [LinearMap.adjoint_inner_right,PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  change inner ℂ (phaseAt α w j * y j) (x j) = inner ℂ (y j) ((phaseAt α w j)⁻¹ * x j)
  rw [RCLike.inner_apply,RCLike.inner_apply,map_mul,phase_star]
  ring

def rotateCut (α : ℝ) (A : Window H →ₗ[ℂ] Window H) :=
  embedded (twist α 0 H) (twist α (-1) H) A

theorem rotate_sampled (α : ℝ) (k : ℕ) (c : ℝ → ℂ) (H : ℕ) :
    sampled H (normalizedTap α k c H) = rotateCut α (sampled H (correctedTap α k c H)) := by
  apply LinearMap.ext
  intro x
  ext i
  change (∑ s : Fin (2*H), normalizedTap α k c H (i.rev.val+s.val+1) * x s) =
    phaseAt α (-1) i * (∑ s : Fin (2*H), correctedTap α k c H (i.rev.val+s.val+1) *
      (LinearMap.adjoint (twist α 0 H).toLinearMap x) s)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have m := congrArg Inv.inv (phase_split α i s)
  rw [mul_inv,inv_inv,inv_inv] at m
  rw [normalized_eq,← m,adjoint_twist]
  ring

end Rect
end Chirp
#print axioms Chirp.Rect.normalized_eq
#print axioms Chirp.Rect.adjoint_twist
#print axioms Chirp.Rect.rotate_sampled
