import CorrectedSpectrum

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
namespace Plan
open Forecast Expansion Paths
variable {α η : ℝ} {k H : ℕ} (P : Plan α k) {v : ℝ} {r : P.tiles}
variable {c : ℝ → ℂ} {l u : ℝ}

/-- All requirements for the corrected estimates, uniformly on the
entire set of retained frequencies. The amplitude can vary with v. -/
theorem uniform_returns (R : ReturnBand α k c l u) :
    ∃ B M : ℝ, 1 ≤ M ∧ ∀ᶠ H : ℕ in atTop, ∀ r : P.tiles, ∀ v ∈ (P.part r.val.1).pts,
      ReturnData (indices α 0 r.val) (indices α (-1) r.val) (P.depth r) k
        α v B M (eps H) (P.G.forward H v) (chirpEndpoint α H (k+2) v) (c v) := by
  obtain ⟨B,_,p⟩ := P.uniform_point
  obtain ⟨D,hd⟩ := (isCompact_Icc (a := l) (b := u)).exists_bound_of_continuousOn
    R.smooth.continuous.continuousOn
  obtain ⟨M,hM,t⟩ := uniform_cost fun r : P.tiles =>
    major (indices α 0 r.val) (indices α (-1) r.val) (P.depth r) α B D
  refine ⟨B,M,hM,?_⟩
  filter_upwards [p,eps_small M (by norm_num : (0:ℝ) < 1/2)] with H h s
  intro r v m
  have b := h r v m
  obtain ⟨a,e⟩ := max_le_iff.mp (t r)
  obtain ⟨d,f⟩ := max_le_iff.mp e
  obtain ⟨w,y⟩ := max_le_iff.mp f
  refine ⟨b,a,?_,w,y,fun nz => b.support _ (return_distance R nz),s.le⟩
  by_cases hv : v ∈ Icc l u
  · exact (hd _ hv).trans d
  rw [R.supp _ hv,norm_zero]
  exact zero_le_one.trans hM

/-- Equations (3)-(5) on the same tiles, using the full endpoint series
and the physical return scale of the sampled reduction. -/
theorem uniform_corrected (R : ReturnBand α k c l u) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℕ in atTop, ∀ r : P.tiles, ∀ v ∈ (P.part r.val.1).pts,
      Corrected (P.blockAt H c r v) (P.depth r) k α v (eps H) C (P.G.forward H v) (c v) ∧
      (P.depth r = k →
        ‖remnant (P.depth r) k (P.G.forward H v) (chirpEndpoint α H (k+2) v)
          (scaled H k c v) - (eps H:ℂ)^(k+1)*criticalTerm α v k (c v)‖ ≤ C*eps H^(k+3)) := by
  obtain ⟨B,M,hM,p⟩ := P.uniform_returns R
  refine ⟨max M (correctedCost M),hM.trans (le_max_left _ _),?_⟩
  filter_upwards [p] with H h
  intro r v m
  have a := h r v m
  exact ⟨a.spectrum (le_max_right _ _),fun z => (a.signed_residual z).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg a.ep.le _))⟩

/-- The singular values and the actual rank approximation for every
path of the assembled A.4 model, using a common allowance. -/
theorem sampled_corrected (R : ReturnBand α k c l u) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℕ in atTop, ∀ i : P.Slot H,
      let v := P.frequency H i
      let n := P.depth i.1
      let A := P.path H c i
      Corrected A n k α v (eps H) C (P.G.forward H v) (c v) ∧
        ∃ F : Coeff (P.labelsAt H 0 i) →ₗ[ℂ] Coeff (P.labelsAt H (-1) i),
          finrank ℂ F.range ≤ charge n k (criticalTerm α v k (c v)) ∧
          ‖(A-F).toContinuousLinearMap‖ ≤ C*eps H^(k+2) := by
  obtain ⟨C,hc,p⟩ := P.uniform_corrected R
  refine ⟨C,hc,?_⟩
  filter_upwards [p,P.ready] with H t h
  intro i v n A
  have b := (t i.1 v (P.slot_in_tile h i)).1
  exact ⟨b,b.rank_approximation⟩

end Plan
end Rect
end Chirp
#print axioms Chirp.Rect.Plan.uniform_returns
#print axioms Chirp.Rect.Plan.uniform_corrected
#print axioms Chirp.Rect.Plan.sampled_corrected
