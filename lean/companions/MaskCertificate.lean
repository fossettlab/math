import MaskHankel
import MaskBudget
import MaskInterior
import MaskExcess

open MeasureTheory Set Filter Topology Module
open scoped ContDiff Classical
noncomputable section
namespace Chirp
namespace Correction
open Expansion Rect Paths Counts

/-- A certificate at horizon H with rank n. The same c, δ and C work
for all sufficiently large H. The last two fields concern the ordinary
Hankel matrix. B is not required to have Hankel structure. -/
structure Certificate (α : ℝ) (k : ℕ) (b δ x : ℝ) (c : ℝ → ℂ) (C : ℝ) (H n : ℕ) : Prop where
  positive : 0 < H
  rank : (n:ℝ)/H < x
  lags : ∀ d, correctedTap α k c H d ≠ chirpTap α H d →
    0 < d ∧ d ≤ 2*H ∧ (k = 0 ∨ H < d)
  pad : ∀ d, 2*H < d → correctedTap α k c H d = 0
  gain : Gain α k c H ((b-δ/2)*eps H^(k+1))
  room : (b-δ/2)*eps H^(k+1) + price (2*H)*(C*eps H^(k+2)) < b*eps H^(k+1)
  singular : (hankel (2*H) (correctedTap α k c H)).singularValues n ≤ C*eps H^(k+2)
  matrix : ∃ B : Window H →ₗ[ℂ] Window H, finrank ℂ B.range ≤ n ∧
    ‖(hankel (2*H) (correctedTap α k c H)-B).toContinuousLinearMap‖ ≤ C*eps H^(k+2)

namespace Design
variable {α b δ ν η v l u : ℝ} {k H : ℕ} (D : Design α k b δ)

theorem certificate {x : ℝ} (hn : 8*D.w < ν) (he : 0 < η)
    (hx : curve α k (b-2*δ) + ν + η ≤ x) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℕ in atTop, ∃ n : ℕ, Certificate α k b δ x D.c C H n := by
  obtain ⟨C,hc,e⟩ := D.hankel_rank hn he
  refine ⟨C,hc,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),e,D.gain_slack,budget_room D.margin b C k]
    with H h r g a
  obtain ⟨n,f,s,m⟩ := r
  exact ⟨n,h,f.trans_le hx,fun _ => tap_support,corrected_pad _ _ _ _,g,a,s,m⟩

end Design
end Correction
end Chirp
#print axioms Chirp.Correction.Design.certificate
