import PhysicalWindow

open MeasureTheory Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
open Expansion

variable {H : ℕ}

lemma phase_split (α : ℝ) (i s : Fin (2*H)) :
    (phaseAt α (-1) i)⁻¹ * phaseAt α 0 s =
      (modulation α H (i.rev.val + s.val + 1))⁻¹ := by
  have e : i.rev.val + s.val + 1 = (i.rev.val + 1) + s.val := by omega
  simp only [phaseAt,if_neg (show (-1:ℝ) ≠ 0 by norm_num),if_true,modulation,e,pow_add]
  simp only [mul_inv]
  ring

/-- Exact identity for any continuous symbol. In particular this includes
all rows with physical lag above 2H before the return tail is removed. -/
theorem compress (α : ℝ) (H : ℕ) {F : ℝ → ℂ} (hf : Continuous F) :
    sampled H (readLag α H F) =
      (crop α (-1) H).comp ((Multiplier.reflect hf).action.comp (inject α 0 H)) := by
  apply LinearMap.ext
  intro x
  ext i
  change (∑ s : Fin (2*H), readLag α H F (i.rev.val + s.val + 1) * x s) =
    (phaseAt α (-1) i)⁻¹ * ((Multiplier.reflect hf).action
      (∑ s : Fin (2*H), (phaseAt α 0 s * x s) • impulse (site 0 s))) (site (-1) i)
  rw [map_sum,lp.coeFn_sum,Finset.sum_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have e : (H:ℤ) - (↑(i.rev.val + s.val + 1 : ℕ) : ℤ) = site (-1) i - site 0 s := by
    rw [lag_index]
    simp only [site,offset,if_neg (show (-1:ℝ) ≠ 0 by norm_num),if_true]
    ring
  rw [readLag,e,← phase_split,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    Multiplier.entry]
  ring

namespace Plan
variable {α l u : ℝ} {k : ℕ} (P : Plan α k) {c : ℝ → ℂ}

/-- The physical coordinates of the full multiplier, prior to tail removal. -/
def fullCut (c : ℝ → ℂ) (H : ℕ) :=
  sampled H (readLag α H (P.G.corrected k c H))

theorem fullCut_apply (R : ReturnBand α k c l u) (hh : 0 < H) (x : Window H) :
    P.fullCut c H x =
      crop α (-1) H (P.G.correctedOp R hh (inject α 0 H x)) := by
  rw [fullCut,compress α H (P.G.corrected_continuous R hh)]
  rfl

theorem multiplier_bound (R : ReturnBand α k c l u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ H : ℕ, ∀ hh : 0 < H, ∀ x : Lattice,
      ‖P.G.correctedOp R hh x‖ ≤ B * H * ‖x‖ := by
  obtain ⟨B,hb,f⟩ := R.corrected_growth P.G.hr
  refine ⟨B,hb,?_⟩
  intro H hh x
  apply Multiplier.gain
  intro z
  have h : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H from hh)
  have sq : Real.sqrt H ≤ (H:ℝ) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg H)]
  exact (f H hh (physical z)).trans (mul_le_mul_of_nonneg_left sq hb)

theorem fullCut_bound (R : ReturnBand α k c l u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ H : ℕ, 0 < H → ∀ x : Window H,
      ‖P.fullCut c H x‖ ≤ B * H * ‖x‖ := by
  obtain ⟨B,hb,f⟩ := P.multiplier_bound R
  refine ⟨B,hb,?_⟩
  intro H hh x
  rw [P.fullCut_apply R hh]
  apply (crop_norm _ _ _ _).trans
  simpa only [inject_norm] using f H hh (inject α 0 H x)

end Plan

end Rect
end Chirp
#print axioms Chirp.Rect.compress
#print axioms Chirp.Rect.Plan.fullCut_apply
#print axioms Chirp.Rect.Plan.multiplier_bound
#print axioms Chirp.Rect.Plan.fullCut_bound
