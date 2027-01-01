import CountMargins

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
namespace Plan
open Forecast Expansion Paths
variable {α η : ℝ} {k H : ℕ} (P : Plan α k) {v : ℝ} {r : P.tiles}

/-- Insert the A.4 rank and norm edits in the two path comparisons.
The test margins shrink at rate 1/H after rescaling by e^j.
The only fixed loss here is the rank allowance for omitted mass. -/
theorem sharp_cut_counts (good : P.Good η) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℕ in atTop,
      let t := b*eps H^(k+1)
      let N := Fintype.card (active (sampled H (chirpTap α H)) t)
      (P.predicted H (b+C/H):ℝ) < N + η*H ∧
      (N:ℝ) < P.predicted H (b-C/H) + η*H := by
  obtain ⟨l,u,R⟩ := zero_band P.parameters.1 P.parameters.2.1 k
  obtain ⟨D,hd,a⟩ := P.cut_counts good R
  obtain ⟨F,hf,f⟩ := P.band_counts hb
  refine ⟨D+F,by linarith,?_⟩
  filter_upwards [a,f,(tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
    Tendsto (fun H : ℕ => D/H) atTop (𝓝 0)).eventually (gt_mem_nhds (half_pos hb)),
    eventually_gt_atTop (0:ℕ)] with H q s small h
  intro t N
  let δ := D/(H:ℝ)^(k+2)
  change D / H < b/2 at small
  have p := eps_pos h
  have m : 0 ≤ D / H := by positivity
  have r := s (b+D/H) ⟨by linarith,by linarith⟩
  have z := s (b-D/H) ⟨by linarith,by linarith⟩
  dsimp only at q r z
  simp only [zero_taps] at q
  have t0 : 0 ≤ t := by unfold t; positivity
  have t1 : 0 ≤ (b-D/H)*eps H^(k+1) :=
    mul_nonneg (by linarith) (by positivity)
  have a : δ ≤ D / H * eps H^(k+1) :=
    (show δ = (D/H)/(H:ℝ)^(k+1) by
      unfold δ
      rw [show k+2 = 1+(k+1) by omega,pow_add,pow_one]
      simp only [div_eq_mul_inv,mul_inv_rev]; ring).le.trans (eps_enlarge m h (k+1))
  have lo : (b-D/H)*eps H^(k+1) + δ ≤ t := by unfold t; linarith
  have hi : t + δ ≤ (b+D/H)*eps H^(k+1) := by unfold t; linarith
  rw [show b+(D+F)/H = b+D/H+F/H by ring,
    show b-(D+F)/H = b-D/H-F/H by ring]
  constructor
  · exact (Nat.cast_le.mpr (r.1.trans (P.count_mono _ hi))).trans_lt (q t t0).2
  exact (Nat.cast_le.mpr (Paths.count_mono (sampled H (chirpTap α H)) lo)).trans_lt
    (((q _ t1).1).trans_le (add_le_add_left (Nat.cast_le.mpr z.2) _))

end Plan
end Rect
end Chirp
#print axioms Chirp.Rect.Plan.sharp_cut_counts
