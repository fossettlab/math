import SpectralCut
import Mathlib.Analysis.InnerProductSpace.SingularValues

theorem Forecast.sigma_eq_mathlib {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [FiniteDimensional ℂ X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [FiniteDimensional ℂ Y] (J : X →ₗ[ℂ] Y) (i : Forecast.Index X) :
    Forecast.sigma J i = J.singularValues i.val :=
  (J.singularValues_fin rfl i).symm

#print axioms Forecast.sigma_eq_mathlib
