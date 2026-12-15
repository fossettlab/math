import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace Forecast
open Module
noncomputable section

abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev UnitSphere (n : ℕ) := ↥(Metric.sphere (0 : Rn (n+1)) (1 : ℝ))

/-- Exactly the positive-dimensional real sphere statement of Borsuk–Ulam. -/
def RealAntipodes : Prop := ∀ n : ℕ, ∀ f : C(UnitSphere (n+1), Rn (n+1)),
    ∃ x, f x = f (-x)

theorem complex_antipodes (bu : RealAntipodes)
    {X Z : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [FiniteDimensional ℂ X] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [FiniteDimensional ℂ Z] (lt : finrank ℂ Z < finrank ℂ X)
    (f : X → Z) (cont : Continuous f) : ∃ x, ‖x‖ = 1 ∧ f x = f (-x) := by
  letI := InnerProductSpace.rclikeToReal ℂ X
  let n := 2 * finrank ℂ X - 2
  have hx : finrank ℝ X = n+1+1 := by
    rw [finrank_real_of_complex]
    unfold n
    omega
  have hz : finrank ℝ Z ≤ n+1 := by
    rw [finrank_real_of_complex]
    unfold n
    omega
  let e : Rn (n+1+1) ≃ₗᵢ[ℝ] X := by
    rw [← hx]
    exact (stdOrthonormalBasis ℝ X).repr.symm
  let pad := Rn (n+1-finrank ℝ Z)
  let d : (Z × pad) ≃L[ℝ] Rn (n+1) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      unfold pad Rn
      rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
      omega)
  let g : C(UnitSphere (n+1), Rn (n+1)) :=
    ⟨fun x => d (f (e x.val), 0),
      d.continuous.comp ((cont.comp (e.continuous.comp continuous_subtype_val)).prodMk
        continuous_const)⟩
  obtain ⟨x, h⟩ := bu n g
  refine ⟨e x.val, ?_, ?_⟩
  · rw [e.norm_map]
    simpa [Metric.mem_sphere] using x.property
  · have he : f (e x.val) = f (e (-x.val)) :=
      congrArg Prod.fst (d.injective h)
    rw [map_neg] at he
    exact he

#print axioms complex_antipodes
end
end Forecast
