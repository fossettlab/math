import PathEntries

open MeasureTheory Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
open Expansion

namespace Plan
variable {α η : ℝ} {k : ℕ} (P : Plan α k) {w : ℝ} {a : ℤ} {H p : ℕ}
  {l u : ℝ} {c : ℝ → ℂ}

lemma blank_band (hw : edge w) (hl : 0 ≤ l) (hu : u ≤ 1)
    (empty : ∀ v ∈ Ioo l u, ∀ y, ¬ P.kept v y) :
    2*(u-l) ≤ 2-P.mass w := by
  have sub : Ioo l u ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo hl hu
  have pos (v : ℝ) : 0 ≤ P.missing w v := by
    apply integral_nonneg
    intro y
    change 0 ≤ P.dropped w v y
    unfold dropped weight
    split <;> positivity
  obtain ⟨i,e⟩ := P.missing_integral hw
  have h := setIntegral_mono_set i (Eventually.of_forall pos)
    (show Ioo l u ≤ᵐ[volume] Ioo (0:ℝ) 1 from Eventually.of_forall fun _ => @sub _)
  have b : EqOn (P.missing w) (fun _ => 2) (Ioo l u) := by
    intro v hv
    have eq : P.dropped w v = weight w (speedAt α v) := by
      funext y
      exact if_neg (empty v hv y)
    obtain ⟨a,d⟩ := speed_domain P.parameters.1 P.parameters.2.1 (sub hv)
    rw [missing,eq,setIntegral_congr_set Ioo_ae_eq_Ico]
    exact (window_mass hw ((sub hv).1.trans_le a) d).2
  rw [e,setIntegral_congr_fun measurableSet_Ioo b,setIntegral_const,
    Real.volume_real_Ioo,smul_eq_mul] at h
  linarith [le_max_left (u-l) (0:ℝ)]

/-- An interval whose full multiplicity costs at least η cannot
disappear from the retained family. -/
lemma occupied (good : P.Good η) (hl : 0 ≤ l) (hu : u ≤ 1) (large : η ≤ 4*(u-l)) :
    ∃ v ∈ Ioo l u, ∃ y, P.kept v y := by
  by_contra! empty
  have a := P.blank_band (.inl rfl : edge 0) hl hu empty
  have b := P.blank_band (.inr rfl : edge (-1)) hl hu empty
  linarith [P.omitted_eq,P.coverage good]

/-- A positive check on the actual carrier set. Every fixed band of
width at least η/4 contains a slot for all sufficiently large H. -/
theorem occupied_slot (good : P.Good η) (hl : 0 ≤ l) (hu : u ≤ 1)
    (large : η ≤ 4*(u-l)) :
    ∀ᶠ H : ℕ in atTop, ∃ s : P.Slot H, P.frequency H s ∈ Ioo l u := by
  obtain ⟨v,hv,y,r,hr,m⟩ := P.occupied good hl hu large
  let J := P.part r.1
  let T : Seg := ⟨v,min J.hi u⟩
  have vJ : v ∈ J.pts := m.1
  have f : T.fits 0 1 :=
    ⟨hl.trans hv.1.le,lt_min vJ.2 hv.2,(min_le_right _ _).trans hu⟩
  have inc : T.pts ⊆ J.pts ∩ Ioo l u := by
    intro x hx
    have h : v ≤ x ∧ x < min J.hi u := hx
    obtain ⟨a,b⟩ := lt_min_iff.mp h.2
    exact ⟨⟨vJ.1.trans h.1,a⟩,hv.1.trans_le h.1,b⟩
  obtain ⟨j,i⟩ := P.tile_mem hr
  have grow : Tendsto (fun H => T.count (P.L H r)) atTop atTop :=
    (Seg.count_grows f).comp (Seg.count_grows (P.base_fits j i))
  filter_upwards [P.ready,grow.eventually (eventually_gt_atTop 0)] with H h b
  letI : NeZero (P.L H r) := ⟨(h.2 r hr).ne'⟩
  rw [← Seg.carrier_count f] at b
  obtain ⟨z,hz⟩ := Finset.card_pos.mp b
  obtain ⟨g,t⟩ := inc ((Seg.carrier_mem f z).mp hz)
  exact ⟨⟨⟨r,hr⟩,z,(Seg.carrier_mem (P.part_fits j) z).mpr g⟩,t⟩

end Plan

end Rect
end Chirp
#print axioms Chirp.Rect.Plan.occupied_slot
