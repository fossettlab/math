import RawFrame

open MeasureTheory Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
open Expansion

namespace Plan
variable {α η : ℝ} {k : ℕ} (P : Plan α k) {w : ℝ} {a : ℤ} {H p : ℕ}
  {l u : ℝ} {c : ℝ → ℂ}

/-- Include the small scale in the third diagonal, exactly as in paths. -/
def scaled (H k : ℕ) (c : ℝ → ℂ) (v : ℝ) := returnScale H k * c v

def mult (h : P.Ready H) (r : P.tiles) (f : ℝ → ℂ) : P.Fiber H r →ₗ[ℂ] P.Fiber H r :=
  @nodeMap _ ⟨(h.2 r.val r.property).ne'⟩ f (P.nodes H r.val)

lemma mult_apply (h : P.Ready H) (r : P.tiles) (f : ℝ → ℂ)
    (x : P.Fiber H r) (j : P.nodes H r.val) :
    P.mult h r f x j = f (P.frequency H ⟨r,j⟩) * x j := rfl

lemma mult_return (h : P.Ready H) (r : P.tiles) (c : ℝ → ℂ) (x : P.Fiber H r) :
    P.mult h r (scaled H k c) x = returnScale H k • P.mult h r c x := by
  ext j
  rw [mult_apply,PiLp.smul_apply,smul_eq_mul,mult_apply,scaled,mul_assoc]

theorem tile_region (r : P.tiles) : (P.part r.val.1).pts ⊆ P.G.region := by
  intro v m
  have t := (P.tile_mem r.property).1
  have hv := P.part_mem m
  apply (openBands_guard P.G.active P.G.hr P.G.hu).2.1
  rcases P.branch _ t with e|e
  · left; exact Icc_subset_Icc e.1 e.2.2 hv
  · right; exact Icc_subset_Icc e.1 e.2.2 hv

theorem slot_region (h : P.Ready H) (i : P.Slot H) : P.frequency H i ∈ P.G.region := by
  letI : NeZero (P.L H i.1.val) := ⟨(h.2 _ i.1.property).ne'⟩
  have t := (P.tile_mem i.1.property).1
  exact P.tile_region i.1 ((Seg.carrier_mem (P.part_fits t) i.2.val).mp i.2.property)

/-- The constants are uniform over all slots, including the inactive side. -/
theorem node_bounds (R : ReturnBand α k c l u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ H : ℕ, ∀ _h : P.Ready H, ∀ i : P.Slot H,
      let v := P.frequency H i
      ‖P.G.forward H v‖ + ‖chirpEndpoint α H (k+2) v‖ + ‖scaled H k c v‖ ≤ B := by
  obtain ⟨A,ha,b⟩ := (quadratic_factors P.G.active P.G.hr P.G.below P.G.hu (k+2)).2 0
  obtain ⟨D,d⟩ := (isCompact_Icc (a := l) (b := u)).exists_bound_of_continuousOn
    R.smooth.continuous.continuousOn
  refine ⟨A+A+max D 0,by positivity,?_⟩
  intro H h i v
  have t : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H from h.1)
  obtain ⟨_,_,f,g⟩ := b H t v (P.slot_region h i)
  rw [iteratedDeriv_zero] at f g
  have e : ‖c v‖ ≤ max D 0 := by
    by_cases m : v ∈ Icc l u
    · exact (d v m).trans (le_max_left _ _)
    rw [R.supp v m,norm_zero]
    exact le_max_right _ _
  exact add_le_add (add_le_add f (g.trans (div_le_self ha (Real.one_le_sqrt.mpr t))))
    (by rw [scaled,norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _)
      (return_scale_le h.1 k)).trans e)

theorem paths_bound (R : ReturnBand α k c l u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ H : ℕ, P.Ready H → ∀ x, ‖P.paths H c x‖ ≤ B * ‖x‖ := by
  obtain ⟨B,hb,b⟩ := P.node_bounds R
  exact ⟨B,hb,fun H h => model_bound _ _ _ _ _ _ hb (b H h)⟩

theorem mult_gain (h : P.Ready H) (r : P.tiles) (f : ℝ → ℂ) {B : ℝ}
    (hb : 0 ≤ B) (b : ∀ i : P.Slot H, ‖f (P.frequency H i)‖ ≤ B) (x : P.Fiber H r) :
    ‖P.mult h r f x‖ ≤ B * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).mp
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mult_apply,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (b ⟨r,i⟩) _) (sq_nonneg _)

end Plan

end Rect
end Chirp
#print axioms Chirp.Rect.Plan.tile_region
#print axioms Chirp.Rect.Plan.slot_region
#print axioms Chirp.Rect.Plan.node_bounds
#print axioms Chirp.Rect.Plan.paths_bound
#print axioms Chirp.Rect.Plan.mult_gain
