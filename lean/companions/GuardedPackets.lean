import CarrierLimit

open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Rect
open Expansion
open scoped Classical

namespace Plan
variable {α η : ℝ} {k : ℕ} (P : Plan α k) {J I : Seg} {v y w : ℝ} {a : ℤ}

/-- The normalized enlarged time window is the one used by A.3's
position projection. Test it against the actual integer cut boundaries. -/
theorem cut_windows (r : P.tiles) (ha : a ∈ P.allowed)
    {H : ℕ} (hh : 0 < H) {m : ℤ}
    (hm : m ∈ (P.group r a ha).band.tube a H (P.base r.val.2).pts) :
    (m ∈ Ico (0:ℤ) (2*H) ↔ a ∈ indices α 0 r.val) ∧
    (m ∈ Ico (-(H:ℤ)) H ↔ a ∈ indices α (-1) r.val) := by
  have h : (0:ℝ) < H := by exact_mod_cast hh
  have he : (m:ℝ)/H ∈ (P.group r a ha).window := hm
  rw [← P.window_membership r ha he (.inl rfl : edge 0),
    ← P.window_membership r ha he (.inr rfl : edge (-1))]
  simp only [mem_Ico,le_div_iff₀ h,div_lt_iff₀ h,zero_mul,zero_add,neg_one_mul]
  rw [show (-1:ℝ)+2 = 1 by norm_num,one_mul]
  norm_cast

/-- The pairwise Gram theorem on the constructed keys and samples.
Its constant may depend on the pair but is independent of the horizon. -/
theorem cross (r s : P.tiles) {b : ℤ} (ha : a ∈ P.allowed) (hb : b ∈ P.allowed)
    (ne : r ≠ s ∨ a ≠ b) {p : ℕ} (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, ∀ h : P.Ready H,
      let x := P.sample h r a ha
      let y := P.sample h s b hb
      ∃ R E : Amplitudes y.J →ₗ[ℂ] Amplitudes x.J,
        GroupData.gramMap (phase_measurable α) x y = R+E ∧
        (Module.finrank ℂ R.range : ℝ) ≤ 8*(Real.sqrt H+1) ∧
        ∀ v, ‖E v‖ ≤ C/(H:ℝ)^p * ‖v‖ := by
  obtain ⟨C,hc,g⟩ := GroupData.cross_bound _ _ (phase_measurable α)
    (P.separated r s ha hb ne) hp
  exact ⟨C,hc,fun H h => g H (by exact_mod_cast Nat.succ_le_of_lt h.1)
    (P.sample h r a ha) (P.sample h s b hb)⟩

theorem in_region (r : P.tiles) (ha : a ∈ P.allowed) :
    covers (P.group r a ha).band P.G.region := (P.spec (P.tile_mem r.property).1).inRegion

theorem sharp (r : P.tiles) (ha : a ∈ P.allowed) {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, ∀ h : P.Ready H,
      let s := P.sample h r a ha
      RowEstimate (fun x => P.G.sharpOp h.1 (s.map (phase_measurable α) x))
        (P.G.twoSteps n H a s.a s.J) (16*(Real.sqrt H+1)) (C/(H:ℝ)^n) := by
  obtain ⟨C,hc,f⟩ := P.G.sharp_sample _ (P.in_region r ha) hn
  exact ⟨C,hc,fun H h => f H h.1 (P.sample h r a ha)⟩

theorem corrected (r : P.tiles) (ha : a ∈ P.allowed)
    {c : ℝ → ℂ} {l u : ℝ} (hc : ReturnBand α k c l u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, ∀ h : P.Ready H,
      let s := P.sample h r a ha
      RowEstimate (fun x => P.G.correctedOp hc h.1 (s.map (phase_measurable α) x))
        (P.G.threeSteps (k+2) H k c a s.a s.J) (16*(Real.sqrt H+1)) (C/(H:ℝ)^(k+2)) := by
  obtain ⟨C,hC,f⟩ := P.G.corrected_sample _ (P.in_region r ha) hc
  exact ⟨C,hC,fun H h => f H h.1 (P.sample h r a ha)⟩

end Plan

/-- Geometry and density in Appendix A.1 for the quadratic chirp.
One finite plan for all sufficiently large horizons. The individual
samples, separation and integral and count identities are Plan lemmas.
This statement does not assemble the global operator in equation (A.1). -/
theorem guarded_rectangles {α η : ℝ} (ha : 0 < α) (ha' : α < 1)
    (k : ℕ) (he : 0 < η) :
    ∃ P : Plan α k, P.Good η ∧
      (∀ r ∈ P.tiles, ∀ s ∈ P.tiles, r ≠ s → Disjoint (P.box r) (P.box s)) ∧
      (∀ r ∈ P.tiles, ∀ v y : ℝ, (v,y) ∈ P.box r →
        v ∈ Ioo (0:ℝ) 1 ∧ y ∈ Ioo 0 (speedAt α v) ∧
        labels 0 (speedAt α v) y = indices α 0 r ∧
        labels (-1) (speedAt α v) y = indices α (-1) r) ∧
      (∀ (r s : P.tiles) (a b : ℤ) (u : a ∈ P.allowed) (t : b ∈ P.allowed),
        r ≠ s ∨ a ≠ b → (P.group r a u).separated (P.group s b t)) ∧
      P.omitted < η ∧
      (∀ w, edge w → Tendsto (fun H : ℕ => (P.columns w H:ℝ)/H) atTop (𝓝 (P.mass w))) ∧
      ∀ᶠ H : ℕ in atTop, P.Ready H ∧ P.columns 0 H < 2*H ∧ P.columns (-1) H < 2*H ∧
        (2*(H:ℝ)-P.columns 0 H)+(2*(H:ℝ)-P.columns (-1) H) < η*H := by
  obtain ⟨P,h⟩ := plan_exists ha ha' k he
  exact ⟨P,h,fun _ hr _ hs => P.boxes_disjoint hr hs,
    fun _ hr _ _ => P.rectangle hr,fun r s _ _ => P.separated r s,
    P.coverage h,fun w _ => P.column_limit w,P.capacity h⟩

end Rect
end Chirp
#print axioms Chirp.Rect.Plan.cut_windows
#print axioms Chirp.Rect.Plan.cross
#print axioms Chirp.Rect.Plan.sharp
#print axioms Chirp.Rect.Plan.corrected
#print axioms Chirp.Rect.guarded_rectangles
