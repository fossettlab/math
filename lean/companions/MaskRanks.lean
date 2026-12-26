import MaskCost

open MeasureTheory Set Filter Topology Module
open scoped ContDiff Classical
noncomputable section
namespace Chirp
namespace Correction
open Expansion Rect Paths Counts
namespace Design
variable {α b δ ν η v l u : ℝ} {k H : ℕ} (D : Design α k b δ)

/-- This equality is pointwise even at grid frequencies exactly on a
threshold. In particular, equality at the inner level costs no critical
direction on the core. -/
theorem charge_score (hv : v ∈ Ioo (0:ℝ) 1) (n : ℕ) (act : 0 < n → v < α) :
    (charge n k (criticalTerm α v k (D.c v)) : ℝ) = score k n (D.keep v) := by
  rw [score_cases]
  rcases lt_trichotomy n k with h|rfl|h
  · simp [charge,h]
  · by_cases m : v ∈ D.core
    · rcases le_or_gt (W α n v) (b-2*δ) with t|t
      · simp [charge,Ne,D.cancel_iff hv act,keep,m,test,← test_weight hv α (b-2*δ) n,t,t.not_gt]
      simp [charge,Ne,D.cancel_iff hv act,keep,m,test,← test_weight hv α (b-2*δ) n,t,t.not_ge]
    simp [charge,Ne,D.cancel_iff hv act,keep,m]
  simp [charge,h.ne',h.not_gt]

variable (P : Plan α k)

/-- The actual charge of the sampled paths has a limit for every fixed
plan. It counts the uncancelled critical directions, not their size. -/
theorem required_limit :
    Tendsto (fun H : ℕ => (P.required H D.c:ℝ) / H) atTop (𝓝 (retainedMass P D.keep)) := by
  apply (score_limit P D.rule).congr'
  filter_upwards [P.ready] with H h
  simp only [scoreSum,Plan.required,Nat.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have r := P.tile_geometry (r := i.1) (P.slot_in_tile h i)
  exact (D.charge_score r.1 _ r.2.2.1).symm

theorem integrated (good : P.Good η) :
    curve α k (b-2*δ) - η < retainedMass P D.keep ∧
    retainedMass P D.keep ≤ curve α k (b-2*δ) + 8*D.w := by
  obtain ⟨l,h⟩ := mass_close P good D.rule
  exact ⟨sub_lt_iff_lt_add.mpr (D.cost_bounds.1.trans_lt h),l.trans D.cost_bounds.2⟩

theorem physical_rank (good : P.Good η) (small : 8*D.w < ν) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℕ in atTop,
      ∃ F : Window H →ₗ[ℂ] Window H,
        (finrank ℂ F.range:ℝ) < (curve α k (b-2*δ) + ν + η)*H ∧
        ‖(sampled H (correctedTap α k D.c H)-F).toContinuousLinearMap‖ ≤ C*eps H^(k+2) := by
  obtain ⟨C,hc,t⟩ := P.physical_approximation good D.band
  have u : retainedMass P D.keep < curve α k (b-2*δ) + ν :=
    (D.integrated P good).2.trans_lt (by linarith)
  refine ⟨C,hc,?_⟩
  filter_upwards [t,(D.required_limit P).eventually (gt_mem_nhds u),
    eventually_gt_atTop (0:ℕ)] with H e r p
  obtain ⟨F,h,f⟩ := e
  have kH := (div_lt_iff₀ (show (0:ℝ) < H by exact_mod_cast p)).mp r
  exact ⟨F,by linarith,f⟩

end Design
end Correction
end Chirp
#print axioms Chirp.Correction.Design.charge_score
#print axioms Chirp.Correction.Design.required_limit
#print axioms Chirp.Correction.Design.integrated
#print axioms Chirp.Correction.Design.physical_rank
