import UniformReturn
import SharpCounts

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
namespace Plan
open Forecast Expansion Paths
variable {α η : ℝ} {k H : ℕ} (P : Plan α k) {v : ℝ} {r : P.tiles}
variable {c : ℝ → ℂ} {l u : ℝ}

/-- Add the rank charges, not the norm errors. -/
def required (H : ℕ) (c : ℝ → ℂ) :=
  ∑ i : P.Slot H, charge (P.depth i.1) k
    (criticalTerm α (P.frequency H i) k (c (P.frequency H i)))

theorem count_budget (R : ReturnBand α k c l u) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℕ in atTop,
      P.pathCount H c (C*eps H^(k+2)) ≤ P.required H c := by
  obtain ⟨C,hc,p⟩ := P.sampled_corrected R
  refine ⟨C,hc,?_⟩
  filter_upwards [p,eventually_gt_atTop (0:ℕ)] with H a h
  have q := eps_pos h
  have b := zero_lt_one.trans_le hc
  apply Finset.sum_le_sum
  intro i _
  have r := (a i).1.rank_test
  exact not_lt.mp (fun l => r.not_gt ((gt_iff _ (by positivity)).mpr l))

theorem model_approximation (R : ReturnBand α k c l u) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℕ in atTop,
      ∃ F : P.Space H 0 →ₗ[ℂ] P.Space H (-1),
        finrank ℂ F.range ≤ P.required H c ∧
        ‖(P.paths H c-F).toContinuousLinearMap‖ ≤ C*eps H^(k+2) := by
  obtain ⟨C,hc,p⟩ := P.count_budget R
  refine ⟨C,hc,?_⟩
  filter_upwards [p,eventually_gt_atTop (0:ℕ)] with H a h
  have q := eps_pos h
  have b := zero_lt_one.trans_le hc
  have t : 0 ≤ C*eps H^(k+2) := by positivity
  rw [← P.paths_count H c t] at a
  exact approximation _ (le_of_not_gt (fun s => a.not_gt ((gt_iff _ t).mp s)))

lemma eps_enlarge {C : ℝ} (hc : 0 ≤ C) {H : ℕ} (hh : 0 < H) (j : ℕ) :
    C/(H:ℝ)^j ≤ C*eps H^j := by
  have b : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H from hh)
  have s : 0 < Real.sqrt H := zero_lt_one.trans_le (Real.one_le_sqrt.mpr b)
  have a : Real.sqrt H ≤ (H:ℝ) := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg H)]
  rw [show C/(H:ℝ)^j = C*(1/(H:ℝ))^j by rw [div_pow,one_pow,mul_one_div]]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le s a) _) hc

/-- The rank bound on the actual corrected cut. No count of the number
of carriers enters the norm estimate. -/
theorem physical_approximation (good : P.Good η) (R : ReturnBand α k c l u) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℕ in atTop,
      ∃ F : Window H →ₗ[ℂ] Window H,
        (finrank ℂ F.range:ℝ) < P.required H c + η*H ∧
        ‖(sampled H (correctedTap α k c H)-F).toContinuousLinearMap‖ ≤ C*eps H^(k+2) := by
  obtain ⟨B,hb,p⟩ := P.count_budget R
  obtain ⟨D,hd,t⟩ := P.cut_counts good R
  refine ⟨B+D,by linarith,?_⟩
  filter_upwards [p,t,eventually_gt_atTop (0:ℕ)] with H u w h
  let A := sampled H (correctedTap α k c H)
  let a := B*eps H^(k+2)
  let b := D/(H:ℝ)^(k+2)
  have z := eps_pos h
  have v := zero_lt_one.trans_le hb
  have m : 0 ≤ a := by unfold a; positivity
  have e : 0 ≤ b := by unfold b; positivity
  have card := (w a m).1
  let N := Fintype.card (active A (a+b))
  have q : A.singularValues N ≤ a+b :=
    le_of_not_gt fun f => (lt_irrefl N) ((gt_iff A (add_nonneg m e)).mp f)
  obtain ⟨F,r,y⟩ := approximation A q
  refine ⟨F,(Nat.cast_le.mpr r).trans_lt (card.trans_le
    (add_le_add_left (Nat.cast_le.mpr u) _)),y.trans ?_⟩
  rw [add_mul]
  exact add_le_add_right (eps_enlarge hd h (k+2)) _

end Plan
end Rect
end Chirp
#print axioms Chirp.Rect.Plan.count_budget
#print axioms Chirp.Rect.Plan.model_approximation
#print axioms Chirp.Rect.Plan.physical_approximation
