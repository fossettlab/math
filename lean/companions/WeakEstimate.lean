import TileSpectrum

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast
open Rect Expansion

/-- The cost depends on the length and the uniform coefficient budget
from Appendix A. There is no dependence on exterior dimensions. -/
def weakCost (n : ℕ) (B : ℝ) := (B^2 + (n+1:ℝ)) * B^(n+1)

namespace Point
variable {I O : Finset ℤ} {n k : ℕ} {α v B e : ℝ} {g d : ℂ}
  (s : Point I O n α v B e g d)
include s

theorem signed :
    ‖pivot n g d - (e:ℂ)^(n+1) * coefficient α n v‖ ≤ (n+1:ℝ)*B^(n+1)*e^(n+3) :=
  s.rates.leading_error n

theorem modulus :
    |‖pivot n g d‖ - e^(n+1) * W α n v| ≤ (n+1:ℝ)*B^(n+1)*e^(n+3) := by
  have b := (abs_norm_sub_norm_le _ _).trans s.signed
  rwa [norm_mul,norm_pow,Complex.norm_of_nonneg s.rates.pos.le,s.weight] at b

theorem weak (k : ℕ) :
    |(rectanglePath I O k g d 0).singularValues n - e^(n+1) * W α n v| ≤
      weakCost n B * e^(n+3) := by
  have he := s.rates.pos
  have hb := s.rates.bp
  have b := (s.shape.sharp_error (d := d) k s.nz).trans (mul_le_mul
    (s.rates.size_bound n) (pow_le_pow_left₀ (norm_nonneg _) s.rates.ratio 2)
    (sq_nonneg _) (by positivity))
  apply (abs_sub_le _ ‖pivot n g d‖ _).trans
  exact (add_le_add b s.modulus).trans_eq (by unfold weakCost; ring)

end Point

end Paths
end Chirp
#print axioms Chirp.Paths.Point.signed
#print axioms Chirp.Paths.Point.modulus
#print axioms Chirp.Paths.Point.weak
