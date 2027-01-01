import QuadraticPacket

open MeasureTheory AddCircle Set Module Filter Topology
open scoped ContDiff
noncomputable section
namespace Chirp
namespace Expansion
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

variable {α a b : ℝ} {k n N : ℕ} [NeZero N] {J : Finset (ZMod N)} {c : ℝ → ℂ}

lemma mask_rank (S : Set ℤ) (E : Amplitudes J →ₗ[ℂ] Lattice) :
    finrank ℂ ((timeMask S).comp E).range ≤ finrank ℂ E.range := by
  have s : E.ker ≤ ((timeMask S).comp E).ker := by
    intro x hx
    change timeMask S (E x) = 0
    rw [show E x = 0 from hx,map_zero]
  have m := Submodule.finrank_mono s
  have k₁ := E.finrank_range_add_finrank_ker
  have k₂ := ((timeMask S).comp E).finrank_range_add_finrank_ker
  omega

/-- One common edit, chosen before the output rows. -/
def RowEstimate {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (T U : V → Lattice) (r e : ℝ) :=
  ∃ E : V →ₗ[ℂ] Lattice, (finrank ℂ E.range : ℝ) ≤ r ∧ ∀ S : Set ℤ,
    (finrank ℂ ((timeMask S).comp E).range : ℝ) ≤ r ∧
    ∀ x, ‖timeMask S (T x) - timeMask S (U x) - timeMask S (E x)‖ ≤ e * ‖x‖

lemma row_estimate {T U : Amplitudes J → Lattice} {r e : ℝ}
    (h : ∃ E : Amplitudes J →ₗ[ℂ] Lattice, (finrank ℂ E.range : ℝ) ≤ r ∧
      ∀ x, ‖T x - U x - E x‖ ≤ e * ‖x‖) : RowEstimate T U r e := by
  obtain ⟨E,hr,b⟩ := h
  refine ⟨E,hr,fun S => ⟨(Nat.cast_le.mpr (mask_rank S E)).trans hr,?_⟩⟩
  intro x
  rw [← map_sub,← map_sub]
  exact (mask_norm _ _).trans (b x)

namespace Guards
variable (G : Guards α)

/-- The same sample object used by GroupData.localize and GroupData.cross_bound.
One fixed truncation n applies to the entire family of horizons and samples. -/
theorem sharp_sample (A : GroupData (reflectedPhase α)) (hD : covers A.band G.region)
    (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, ∀ hh : 0 < H, ∀ s : A.Sample (H:ℝ),
      RowEstimate (fun x => G.sharpOp hh (s.map (phase_measurable α) x))
        (G.twoSteps n H A.label s.a s.J) (16*(Real.sqrt H+1)) (C/(H:ℝ)^n) := by
  obtain ⟨C,hc,b⟩ := G.sharp_packet hD hn
  exact ⟨C,hc,fun H hh s => row_estimate (b H hh A.label s.a s.J s.nodes)⟩

/-- With k = j-1 choose the paper's n = j+1 retained endpoint orders.
The corresponding L = n+1 integrations give more than the required precision. -/
theorem corrected_sample (A : GroupData (reflectedPhase α)) (hD : covers A.band G.region)
    (R : ReturnBand α k c a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, ∀ hh : 0 < H, ∀ s : A.Sample (H:ℝ),
      RowEstimate (fun x => G.correctedOp R hh (s.map (phase_measurable α) x))
        (G.threeSteps (k+2) H k c A.label s.a s.J)
        (16*(Real.sqrt H+1)) (C/(H:ℝ)^(k+2)) := by
  obtain ⟨C,hc,b⟩ := G.corrected_packet hD (show 0 < k+2 by omega) R
  exact ⟨C,hc,fun H hh s => row_estimate (b H hh A.label s.a s.J s.nodes)⟩

/-- On the inactive side the only possible return is the k = 0 diagonal. -/
theorem inactive_steps (R : ReturnBand α k c a b) (H n : ℕ) (l i : ℤ)
    (hn : ∀ j : J, α ≤ (j.val.val:ℝ)/N) (x : Amplitudes J) :
    G.threeSteps n H k c l i J x =
      wave α H l i J (physicalDiag (chirpEndpoint α H n) x) +
      if k = 0 then returnScale H k • wave α H l i J (physicalDiag c x) else 0 := by
  have z : physicalDiag (G.forward H) x = 0 := by
    ext j
    change G.forward H ((j.val.val:ℝ)/N) * x j = 0
    rw [forward,forwardFactor,bandGain,if_neg (hn j).not_gt,zero_mul]
  rw [threeSteps_apply,z,map_zero,zero_add]
  by_cases hk : k = 0
  · simp [hk]
  have r : physicalDiag c x = 0 := by
    ext j
    have off : (j.val.val:ℝ)/N ∉ Icc a b := fun h =>
      ((R.active hk).1.trans_le (hn j)).not_ge h.2
    change c ((j.val.val:ℝ)/N) * x j = 0
    rw [R.supp _ off,zero_mul]
  rw [if_neg hk,r,map_zero,smul_zero]

end Guards
end Expansion
end Chirp

#print axioms Chirp.Expansion.Guards.sharp_sample
#print axioms Chirp.Expansion.Guards.corrected_sample
#print axioms Chirp.Expansion.Guards.inactive_steps
