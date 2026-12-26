import PathSamples

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
namespace Plan
open Forecast Expansion Paths
variable {α η : ℝ} {k H : ℕ} (P : Plan α k) {v : ℝ} {r : P.tiles}

def depth (r : P.tiles) :=
  lastIndex (indices α 0 r.val) (indices α (-1) r.val)

/-- Evaluate a path at any physical frequency in a retained band. -/
def blockAt (H : ℕ) (c : ℝ → ℂ) (r : P.tiles) (v : ℝ) :=
  rectanglePath (indices α 0 r.val) (indices α (-1) r.val) k
    (P.G.forward H v) (chirpEndpoint α H (k+2) v) (scaled H k c v)

theorem path_is_block (H : ℕ) (c : ℝ → ℂ) (i : P.Slot H) :
    P.path H c i = P.blockAt H c i.1 (P.frequency H i) := rfl

theorem slot_in_tile (h : P.Ready H) (i : P.Slot H) :
    P.frequency H i ∈ (P.part i.1.val.1).pts := by
  letI : NeZero (P.L H i.1.val) := ⟨(h.2 _ i.1.property).ne'⟩
  exact (Seg.carrier_mem (P.part_fits (P.tile_mem i.1.property).1) i.2.val).mp i.2.property

theorem tile_geometry (m : v ∈ (P.part r.val.1).pts) :
    v ∈ Ioo (0:ℝ) 1 ∧
    Shape (indices α 0 r.val) (indices α (-1) r.val) (P.depth r) ∧
    (0 < P.depth r → v < α) ∧ (∀ k : ℕ, k * speedAt α v < 1 → k ≤ P.depth r+1) := by
  have t := time_mid (P.tile_mem r.property).2 P.hp
  obtain ⟨a,b,i,o⟩ := P.rectangle r.property (v := v) (y := r.val.2.mid) ⟨m,t⟩
  exact ⟨a,geometry P.parameters.1 P.parameters.2.1 a b i o⟩

theorem depth_eq (r : P.tiles) :
    (indices α 0 r.val ∩ indices α (-1) r.val).card = P.depth r + 1 := by
  have m := Seg.mid_mem (P.part_fits (P.tile_mem r.property).1)
  exact (P.tile_geometry (r := r) m).2.1.length

/-- One scalar budget over all retained rectangles and all their frequencies.
Only the order-zero bounds from Appendix A are needed. -/
theorem uniform_point :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ H : ℕ in atTop, ∀ r : P.tiles, ∀ v ∈ (P.part r.val.1).pts,
      Point (indices α 0 r.val) (indices α (-1) r.val) (P.depth r)
        α v B (eps H) (P.G.forward H v) (chirpEndpoint α H (k+2) v) := by
  obtain ⟨A,ha,f⟩ := P.uniform_factors.2 0
  refine ⟨Paths.budget A,budget_big ha,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),eps_small (Paths.budget A) zero_lt_one,
    eps_small A (by norm_num : (0:ℝ) < 1/2)] with H h sm small
  intro r v m
  have t : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H from h)
  obtain ⟨a,s,i,o⟩ := P.tile_geometry m
  obtain ⟨b,c,_,z⟩ := f H t r v m
  rw [iteratedDeriv_zero,Pi.sub_apply,(scales A h).1] at b
  rw [iteratedDeriv_zero,(scales A h).2] at c
  rw [iteratedDeriv_zero,← mul_one_div] at z
  have p := eps_pos h
  have u := (le_mul_of_one_le_left p.le (budget_big ha)).trans sm.le
  have act (hv : v < α) : 1/2 ≤ ‖P.G.forward H v‖ := by
    have l := gain_min P.parameters.1 P.parameters.2.1 hv
    have j := norm_sub_norm_le (leadingGain α v) (P.G.forward H v)
    rw [norm_sub_rev] at j
    have e := mul_le_mul_of_nonneg_left (pow_le_of_le_one p.le u (by decide : (2:ℕ) ≠ 0)) ha
    linarith
  refine ⟨s,P.parameters.1,P.parameters.2.1,a,i,o,act,make_rates ha p sm.le ?_ b z ?_⟩
  · rcases lt_or_ge v α with hv|hv
    · exact .inr ⟨act hv,gain_min P.parameters.1 P.parameters.2.1 hv⟩
    exact .inl ⟨(P.uniform_factors.1 H (zero_lt_one.trans_le t) r v m).2.2 hv,
      if_neg (not_lt.mpr hv)⟩
  rw [show (eps H:ℂ)*endpointLead v = endpointLead v / Real.sqrt H by
    rw [eps,Complex.ofReal_div,Complex.ofReal_one,mul_comm,mul_one_div]]
  exact c

end Plan
end Rect
end Chirp
#print axioms Chirp.Rect.Plan.path_is_block
#print axioms Chirp.Rect.Plan.slot_in_tile
#print axioms Chirp.Rect.Plan.tile_geometry
#print axioms Chirp.Rect.Plan.depth_eq
#print axioms Chirp.Rect.Plan.uniform_point
