import NodeFactors

open MeasureTheory Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
open Expansion

namespace Plan
variable {α η : ℝ} {k : ℕ} (P : Plan α k) {w : ℝ} {a : ℤ} {H p : ℕ}
  {l u : ℝ} {c : ℝ → ℂ}

def stripe (H : ℕ) (z : ℤ) (f : ℝ → ℂ) : P.Space H 0 →ₗ[ℂ] P.Space H (-1) :=
  pathSum fun i : P.Slot H => f (P.frequency H i) •
    stepMap (P.labelsAt H 0 i) (P.labelsAt H (-1) i) z

theorem stripes (H : ℕ) (c : ℝ → ℂ) :
    P.paths H c = P.stripe H 1 (P.G.forward H) +
      P.stripe H 0 (chirpEndpoint α H (k+2)) + P.stripe H (-(k:ℤ)) (scaled H k c) := by
  apply LinearMap.ext
  intro x
  rfl

/-- Read one shifted diagonal in time-major order, with all carriers
of each input label still together. -/
theorem block_stripe (h : P.Ready H) (r : P.tiles) (b : indices α (-1) r.val)
    (z : ℤ) (f : ℝ → ℂ) (x : P.Space H 0) :
    P.block H (-1) ⟨r,b⟩ (P.stripe H z f x) =
      ∑ a : indices α 0 r.val, if b.val = a.val+z then
        P.mult h r f (P.block H 0 ⟨r,a⟩ x) else 0 := by
  ext j
  change f (P.frequency H ⟨r,j⟩) * (∑ a : indices α 0 r.val,
    (if b.val = a.val+z then (1:ℂ) else 0) * x ⟨r,j⟩ a) = _
  rw [Finset.mul_sum,WithLp.ofLp_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  by_cases e : b.val = a.val+z
  · rw [if_pos e,if_pos e,one_mul]
    rfl
  rw [if_neg e,if_neg e,zero_mul,mul_zero]
  rfl

/-- Select an output by its integer label. No clipping of the input
set to the common positions occurs. -/
lemma pick_output (h : P.Ready H) (r : P.tiles) (d : ℤ) (x : P.Fiber H r) :
    (∑ b : indices α (-1) r.val, P.piece h (-1) r b.val (if b.val = d then x else 0)) =
      P.retained h (-1) r d x := by
  unfold retained
  by_cases m : d ∈ indices α (-1) r.val
  · rw [if_pos m,Finset.sum_eq_single_of_mem (⟨d,m⟩ : indices α (-1) r.val) (Finset.mem_univ _)]
    · rw [if_pos rfl]
    intro b _ ne
    rw [if_neg (show b.val ≠ d from fun e => ne (Subtype.ext e)),map_zero]
  rw [if_neg m,LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun b _ => by
    rw [if_neg (show b.val ≠ d from fun e => m (e ▸ b.property)),map_zero]

def route (h : P.Ready H) (r : P.tiles) (a : ℤ) (f : ℝ → ℂ) :=
  (P.retained h (-1) r a).comp (P.mult h r f)

theorem routed_stripe (h : P.Ready H) (z : ℤ) (f : ℝ → ℂ) :
    (P.synthesis h (-1)).comp (P.stripe H z f) =
      ∑ q : P.Key 0, (P.route h q.1 (q.2.val+z) f).comp (P.block H 0 q) := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply,synthesis,LinearMap.sum_apply,LinearMap.sum_apply]
  unfold Key
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro r _
  change (∑ b : indices α (-1) r.val, P.piece h (-1) r b.val
    (P.block H (-1) ⟨r,b⟩ (P.stripe H z f x))) =
    ∑ a : indices α 0 r.val, P.retained h (-1) r (a.val+z)
      (P.mult h r f (P.block H 0 ⟨r,a⟩ x))
  simp_rw [P.block_stripe h,map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => P.pick_output h r (a.val+z)
    (P.mult h r f (P.block H 0 ⟨r,a⟩ x))

/-- The actual restricted three terms of A.4. Coincident labels add. -/
def routed (h : P.Ready H) (c : ℝ → ℂ) (r : P.tiles) (a : ℤ) :=
  P.route h r (a+1) (P.G.forward H) +
  P.route h r a (chirpEndpoint α H (k+2)) +
  P.route h r (a-k) (scaled H k c)

theorem path_action (h : P.Ready H) (c : ℝ → ℂ) :
    (P.synthesis h (-1)).comp (P.paths H c) =
      ∑ q : P.Key 0, (P.routed h c q.1 q.2.val).comp (P.block H 0 q) := by
  rw [P.stripes,LinearMap.comp_add,LinearMap.comp_add,P.routed_stripe,P.routed_stripe,
    P.routed_stripe,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [routed,LinearMap.add_comp,LinearMap.add_comp,add_zero,sub_eq_add_neg]

end Plan

end Rect
end Chirp
#print axioms Chirp.Rect.Plan.stripes
#print axioms Chirp.Rect.Plan.block_stripe
#print axioms Chirp.Rect.Plan.routed_stripe
#print axioms Chirp.Rect.Plan.path_action
