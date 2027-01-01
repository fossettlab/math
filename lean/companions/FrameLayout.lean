import ModulatedCut

open MeasureTheory Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
open Expansion

namespace Plan
variable {α η : ℝ} {k : ℕ} (P : Plan α k) {w : ℝ} {a : ℤ} {H p : ℕ}
  {l u : ℝ} {c : ℝ → ℂ}

/-- A slot is one frequency node in a retained rectangle. A key fixes
the rectangle and a time label, leaving all its nodes free. Only the
slot index depends on the horizon. -/
abbrev Slot (H : ℕ) := Σ r : P.tiles, ↥(P.nodes H r.val)
abbrev Key (w : ℝ) := Σ r : P.tiles, ↥(indices α w r.val)
abbrev Fiber (H : ℕ) (r : P.tiles) := Amplitudes (P.nodes H r.val)

def labelsAt (H : ℕ) (w : ℝ) (i : P.Slot H) := indices α w i.1.val
abbrev Space (H : ℕ) (w : ℝ) := Pack (P.labelsAt H w)

def frequency (H : ℕ) (i : P.Slot H) : ℝ := (i.2.val.val:ℝ) / P.L H i.1.val

/-- One copy of the three-diagonal path for each slot, including
the return with its full scale. -/
def paths (H : ℕ) (c : ℝ → ℂ) : P.Space H 0 →ₗ[ℂ] P.Space H (-1) :=
  model (P.labelsAt H 0) (P.labelsAt H (-1)) k
    (fun i => P.G.forward H (P.frequency H i))
    (fun i => chirpEndpoint α H (k+2) (P.frequency H i))
    (fun i => returnScale H k * c (P.frequency H i))

theorem dimension (H : ℕ) (w : ℝ) :
    finrank ℂ (P.Space H w) = P.columns w H := by
  let e := WithLp.linearEquiv 2 ℂ (∀ i : P.Slot H, Coeff (P.labelsAt H w i))
  refine e.finrank_eq.trans ?_
  rw [Module.finrank_pi_fintype]
  unfold Slot
  rw [Fintype.sum_sigma]
  refine Eq.trans ?_ (Finset.sum_coe_sort P.tiles fun r =>
    (P.nodes H r).card * (indices α w r).card)
  apply Finset.sum_congr rfl
  intro r _
  change (∑ _j : P.nodes H r.val, finrank ℂ (EuclideanSpace ℂ ↥(indices α w r.val))) = _
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul,
    finrank_euclideanSpace,Fintype.card_coe]

/-- Regroup a carrier-major vector by the time coordinate in its path. -/
def block (H : ℕ) (w : ℝ) (q : P.Key w) : P.Space H w →ₗ[ℂ] P.Fiber H q.1 where
  toFun x := WithLp.toLp 2 fun j => x ⟨q.1,j⟩ q.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem block_inner (x y : P.Space H w) :
    (∑ q : P.Key w, ⟪P.block H w q x,P.block H w q y⟫_ℂ) = ⟪x,y⟫_ℂ := by
  rw [PiLp.inner_apply x y]
  unfold Key Slot
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro r _
  simp only [PiLp.inner_apply]
  change (∑ a : indices α w r.val, ∑ j : P.nodes H r.val,
    ⟪x ⟨r,j⟩ a,y ⟨r,j⟩ a⟫_ℂ) = (∑ j : P.nodes H r.val, ∑ a : indices α w r.val,
    ⟪x ⟨r,j⟩ a,y ⟨r,j⟩ a⟫_ℂ)
  exact Finset.sum_comm

theorem block_norm (q : P.Key w) (x : P.Space H w) :
    ‖P.block H w q x‖ ≤ ‖x‖ := by
  have h : ∑ t : P.Key w, ‖P.block H w t x‖^2 = ‖x‖^2 := by
    have e := P.block_inner x x
    simp only [inner_self_eq_norm_sq_to_K] at e
    exact_mod_cast e
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (Finset.single_le_sum (f := fun t => ‖P.block H w t x‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ q)).trans_eq h

lemma key_ne {s t : P.Key w} (ne : s ≠ t) : s.1 ≠ t.1 ∨ s.2.val ≠ t.2.val := by
  obtain ⟨i,a⟩ := s
  obtain ⟨j,b⟩ := t
  by_cases e : i = j
  · subst j
    exact .inr fun h => ne (by rw [show a = b from Subtype.ext h])
  exact .inl e

lemma key_allowed (hw : edge w) (q : P.Key w) : q.2.val ∈ P.allowed :=
  (P.label_guards q.1.property hw q.2.property).1

end Plan

end Rect
end Chirp
#print axioms Chirp.Rect.Plan.dimension
#print axioms Chirp.Rect.Plan.block_inner
#print axioms Chirp.Rect.Plan.block_norm
