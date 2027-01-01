import Assembly
import Sampled

open Module Set
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Counts
open Forecast

abbrev Signal (H : ℕ) := EuclideanSpace ℂ (Fin H)

variable {H : ℕ} (e : Fin H ↪ Fin (2*H))

/-- Insert a signal along an injection of its coordinates, with zeroes elsewhere. -/
def extend (x : Signal H) : Window H :=
  WithLp.toLp 2 (Function.extend e x.ofLp (fun _ => 0))

lemma extend_at (x : Signal H) (i : Fin H) : extend e x (e i) = x i :=
  e.injective.extend_apply x.ofLp (fun _ => 0) i

lemma extend_off (x : Signal H) (j : Fin (2*H)) (h : j ∉ range e) : extend e x j = 0 :=
  Function.extend_apply' x.ofLp (fun _ => 0) j h

def pad : Signal H →ₗᵢ[ℂ] Window H where
  toFun := extend e
  map_add' x y := by
    apply PiLp.ext
    intro i
    rw [PiLp.add_apply]
    by_cases h : i ∈ range e
    · obtain ⟨j,rfl⟩ := h
      simp only [extend_at,PiLp.add_apply]
    · simp only [extend_off _ _ _ h,add_zero]
  map_smul' a x := by
    apply PiLp.ext
    intro i
    rw [PiLp.smul_apply,RingHom.id_apply]
    by_cases h : i ∈ range e
    · obtain ⟨j,rfl⟩ := h
      simp only [extend_at,PiLp.smul_apply]
    · simp only [extend_off _ _ _ h,smul_zero]
  norm_map' x := by
    change ‖extend e x‖ = ‖x‖
    suffices h : ‖x‖^2 = ‖extend e x‖^2 by
      nlinarith [norm_nonneg x,norm_nonneg (extend e x)]
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    apply Fintype.sum_of_injective e e.injective
    · intro i h
      simp [extend_off _ _ _ h]
    · intro i
      rw [extend_at]

/-- The adjoint of zero extension reads back the selected coordinates. -/
theorem pad_adjoint (x : Window H) :
    LinearMap.adjoint (pad e).toLinearMap x = WithLp.toLp 2 (fun i => x (e i)) := by
  apply ext_inner_left ℂ
  intro v
  rw [LinearMap.adjoint_inner_right,PiLp.inner_apply,PiLp.inner_apply]
  symm
  apply Fintype.sum_of_injective e e.injective
  · intro i h
    change ⟪extend e v i,x i⟫_ℂ = 0
    rw [extend_off e _ _ h,inner_zero_left]
  · intro i
    change ⟪v i,x (e i)⟫_ℂ = ⟪extend e v (e i),x (e i)⟫_ℂ
    rw [extend_at]

end Counts
end Chirp
#print axioms Chirp.Counts.pad_adjoint
