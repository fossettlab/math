import FiniteTheorem
import Antipodes
import SphereAntipodes

open Module
namespace Forecast

theorem real_antipodes : RealAntipodes := Chirp.Sphere.real_antipodes

theorem continuous_state_bound {X Y Z : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [FiniteDimensional ℂ X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [FiniteDimensional ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [FiniteDimensional ℂ Z] (J : X →ₗ[ℂ] Y) (τ : ℝ) (ht : 0 ≤ τ)
    (E : X → Z) (D : Z → Y) (ok : ∀ x, ‖J x - D (E x)‖ ≤ τ * ‖x‖)
    (cont : Continuous E) :
    Fintype.card (active J τ) ≤ finrank ℂ Z :=
  continuous_cut_lower J τ ht E D ok cont (complex_antipodes real_antipodes)

#print axioms real_antipodes
#print axioms continuous_state_bound
#print axioms finite_upper
end Forecast
