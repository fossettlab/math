import PathRates

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast
open Rect Expansion

variable {B e : ℝ} {g d G D : ℂ}
variable {A : ℝ}

lemma ratio_error (ha : 0 ≤ A) (he : 0 < e)
    (branch : (g = 0 ∧ G = 0) ∨ (1/2 ≤ ‖g‖ ∧ 1 ≤ ‖G‖))
    (stat : ‖g-G‖ ≤ A*e^2) (den : ‖-D/G‖ ≤ 2*A)
    (err : ‖d-e*D‖ ≤ A*e^3) :
    ‖-d/g-e*(-D/G)‖ ≤ 2*A*(1+2*A)*e^3 := by
  rcases branch with ⟨rfl,rfl⟩|⟨hg,hG⟩
  · simp only [div_zero,mul_zero,sub_zero,norm_zero]; positivity
  have p : g ≠ 0 := norm_pos_iff.mp (by linarith)
  have q : G ≠ 0 := norm_pos_iff.mp (by linarith)
  have eq : g*(-d/g-e*(-D/G)) = -(d-e*D) - (g-G)*(e*(-D/G)) := by
    field_simp
    ring
  have w : ‖e*(-D/G)‖ ≤ e*(2*A) := by
    rw [norm_mul,Complex.norm_of_nonneg he.le]
    exact mul_le_mul_of_nonneg_left den he.le
  have b : (1/2)*‖-d/g-e*(-D/G)‖ ≤ A*e^3 + (A*e^2)*(e*(2*A)) := by
    refine (mul_le_mul_of_nonneg_right hg (norm_nonneg _)).trans ?_
    rw [← norm_mul,eq]
    exact (norm_sub_le _ _).trans (add_le_add (by rwa [norm_neg])
      (by rw [norm_mul]; exact mul_le_mul stat w (norm_nonneg _) (by positivity)))
  linarith

def budget (A : ℝ) := 1+2*A+2*A*(1+2*A)

lemma budget_big (ha : 0 ≤ A) : 1 ≤ budget A := by unfold budget; nlinarith

theorem make_rates (ha : 0 ≤ A) (he : 0 < e) (sm : budget A * e ≤ 1)
    (branch : (g = 0 ∧ G = 0) ∨ (1/2 ≤ ‖g‖ ∧ 1 ≤ ‖G‖))
    (stat : ‖g-G‖ ≤ A*e^2) (size : ‖d‖ ≤ A*e)
    (err : ‖d-e*D‖ ≤ A*e^3) :
    Rates (budget A) e g d G D := by
  have unit := (le_mul_of_one_le_left he.le (budget_big ha)).trans sm
  have le : 2*A ≤ budget A := by unfold budget; nlinarith
  have a : A ≤ budget A := (by linarith : A ≤ 2*A).trans le
  have lead : ‖D‖ ≤ 2*A := by
    have t := norm_le_norm_sub_add ((e:ℂ)*D) d
    rw [norm_mul,Complex.norm_of_nonneg he.le,norm_sub_rev] at t
    have u := mul_le_mul_of_nonneg_left (pow_le_of_le_one he.le unit (by decide : (3:ℕ) ≠ 0)) ha
    exact le_of_mul_le_mul_left (by linarith) he
  have den : ‖-D/G‖ ≤ 2*A := by
    rcases branch with ⟨_,rfl⟩|⟨_,l⟩
    · rw [div_zero,norm_zero]; positivity
    rw [norm_div,norm_neg]
    exact (div_le_self (norm_nonneg _) l).trans lead
  have gap : g = 0 ∨ 1/2 ≤ ‖g‖ := branch.imp And.left And.left
  refine ⟨budget_big ha,he,sm,gap,stat.trans (by gcongr),size.trans (by gcongr),
    lead.trans le,err.trans (by gcongr),?_,den.trans le,
    (ratio_error ha he branch stat den err).trans ?_⟩
  · rcases gap with rfl|l
    · rw [div_zero,norm_zero]; exact mul_nonneg (ha.trans a) he.le
    rw [norm_div,norm_neg,div_le_iff₀ (by linarith : 0 < ‖g‖)]
    nlinarith [mul_le_mul_of_nonneg_right le he.le,
      mul_le_mul_of_nonneg_left l (mul_nonneg (ha.trans a) he.le)]
  exact mul_le_mul_of_nonneg_right (by unfold budget; linarith) (by positivity)

end Paths
end Chirp
#print axioms Chirp.Paths.ratio_error
#print axioms Chirp.Paths.make_rates
