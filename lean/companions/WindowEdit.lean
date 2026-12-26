import ModulatedCut

open MeasureTheory Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
open Expansion

lemma mask_keep {I S : Set ℤ} (h : I ⊆ S) (y : Lattice) :
    timeMask S (timeMask I y) = timeMask I y := by
  apply lp.ext
  funext n
  change S.indicator (I.indicator y) n = I.indicator y n
  by_cases m : n ∈ I
  · exact indicator_of_mem (h m) _
  · simp [m]

lemma mask_drop {I S : Set ℤ} (h : ∀ n ∈ I, n ∉ S) (y : Lattice) :
    timeMask S (timeMask I y) = 0 := by
  apply lp.ext
  funext n
  change S.indicator (I.indicator y) n = 0
  by_cases m : n ∈ I
  · exact indicator_of_notMem (h n m) _
  · simp [m]

/-- If the packet tube lies on one side of a cut, restriction acts
as the identity or as zero up to its localization error. -/
theorem mask_local {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [FiniteDimensional ℂ U] (V : U →ₗᵢ[ℂ] Lattice) {I S : Set ℤ} {keep : Prop}
    [Decidable keep] (side : ∀ n ∈ I, n ∈ S ↔ keep)
    {H p : ℕ} {C : ℝ} (hc : 0 ≤ C)
    (h : SweepBand.Localized V (timeMask I) ⌈Real.sqrt H⌉₊ (C / (H:ℝ)^p)) :
    Edit H p (max 4 C) ((timeMask S).comp V.toLinearMap -
      if keep then V.toLinearMap else 0) := by
  obtain ⟨R,r,b⟩ := h
  have z : (finrank ℂ R.range : ℝ) ≤ 4 * (Real.sqrt H + 1) := by
    have m : (finrank ℂ R.range : ℝ) ≤ 4 * (⌈Real.sqrt H⌉₊:ℝ) := by exact_mod_cast r
    linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (H:ℝ))]
  let T := (timeMask S).comp V.toLinearMap - (if keep then V.toLinearMap else 0)
  have e : OnLarge (4 * (Real.sqrt H+1)) (fun x => ‖T x‖ ≤ C/(H:ℝ)^p * ‖x‖) := by
    apply OnLarge.of_kernel R z
    intro x hx
    apply le_trans _ (b x hx)
    by_cases hk : keep
    · have hi : I ⊆ S := fun n hn => (side n hn).mpr hk
      have u := mask_keep hi (V x)
      change ‖timeMask S (V x) - (if keep then V.toLinearMap else 0) x‖ ≤ _
      rw [if_pos hk]
      change ‖timeMask S (V x) - V x‖ ≤ ‖V x - timeMask I (V x)‖
      have a := mask_norm Sᶜ (V x - timeMask I (V x))
      rw [← mask_sub,map_sub,u] at a
      rw [norm_sub_rev]
      apply le_trans _ a
      exact le_of_eq (congrArg norm (by abel))
    · have u := mask_drop (I := I) (S := S) (fun n hn m => hk ((side n hn).mp m)) (V x)
      change ‖timeMask S (V x) - (if keep then V.toLinearMap else 0) x‖ ≤ _
      rw [if_neg hk,LinearMap.zero_apply,sub_zero]
      simpa only [map_sub,u,sub_zero] using mask_norm S (V x - timeMask I (V x))
  obtain ⟨F,hr,g⟩ := OnLarge.edit T (by positivity) e
  exact Edit.of_bounds hc 4 F hr g

namespace Plan
variable {α w : ℝ} {k H p : ℕ} (P : Plan α k) {a : ℤ}

theorem window_edit (r : P.tiles) (ha : a ∈ P.allowed) (hw : edge w) (hp : 0 < p) :
    ∃ C : ℝ, ∀ H : ℕ, ∀ h : P.Ready H,
      let V := ((P.sample h r a ha).map (phase_measurable α)).toLinearMap
      Edit H p C ((timeMask (rows w H)).comp V - if a ∈ indices α w r.val then V else 0) := by
  obtain ⟨C,hc,b⟩ := (P.group r a ha).localize (phase_measurable α) true hp
  refine ⟨max 4 C,?_⟩
  intro H h V
  have t : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H from h.1)
  have pos := h.1
  have sq : (H:ℝ) ≤ (⌈Real.sqrt H⌉₊:ℝ)^2 :=
    (Real.sq_sqrt (Nat.cast_nonneg _)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil _) 2)
  have loc := b H t _ (by positivity) sq (P.sample h r a ha)
  apply mask_local ((P.sample h r a ha).map (phase_measurable α))
    (I := (P.group r a ha).band.tube a H (P.base r.val.2).pts) _ hc loc
  intro n hn
  have e := P.cut_windows r ha pos hn
  rcases hw with rfl | rfl
  · simpa [rows,offset] using e.1
  · have u : -(H:ℤ) + 2*H = H := by ring
    simpa [rows,offset,u] using e.2

end Plan

end Rect
end Chirp
#print axioms Chirp.Rect.mask_local
#print axioms Chirp.Rect.Plan.window_edit
