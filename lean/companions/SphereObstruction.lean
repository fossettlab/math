import SphereLabels
import SphereLocal

open Set Filter Topology Module
open scoped Classical
noncomputable section
namespace Chirp
namespace Sphere
open Forecast
variable {N k : ℕ} {l : List (Rn N)}
variable {n : ℕ} {c : Rn N → Label n}

/-- Opposite points have opposite labels and nearby labels cannot be
opposites on compact sets away from the origin. -/
structure Coloring (c : Rn N → Label n) : Prop where
  odd : ∀ x ≠ 0, c (-x) = flip (c x)
  localize : ∀ D : Set (Rn N), IsCompact D → (0 : Rn N) ∉ D →
    ∃ ε : ℝ, 0 < ε ∧ ∀ l : List (Rn N), (∀ x ∈ l, x ∈ D) →
      Small l ε → Coherent (l.map c)

def count (c : Rn N → Label n) (k : ℕ) := pull c (mark positive k)

lemma Coloring.equator (h : Coloring c) (k : ℕ) :
    LocalZero k (sides (count c (k+1)) + faces (count c k)) := by
  intro D a b
  obtain ⟨ε,p,z⟩ := h.localize D a b
  refine ⟨ε,p,?_⟩
  intro l _ v s
  have e : (l.map Neg.neg).map c = (l.map c).map flip := by
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro x m
    exact h.odd x (fun t => b (t ▸ v x m))
  have r := mark_flip (z l v s).reverses k
  simp only [sides,count,faces_pull,Pi.add_apply,pull,e]
  exact (congrArg (· + faces (mark positive k) (l.map c)) r).trans (cancel _)

theorem Coloring.odd_count (h : Coloring c) (e : k < N) :
    ∀ᶠ t in atTop, fan (axis N) k (refineN t (faces (count c k))) = 1 := by
  induction k with
  | zero =>
    apply Eventually.of_forall
    intro t
    rw [refined_point,faces,faces,add_zero]
    rfl
  | succ k ih =>
    have b : k < N := by omega
    filter_upwards [ih b,local_equal b (h.equator k)] with t i z
    rw [refined_boundary,z,i]

/-- The mod-two obstruction on a sphere of dimension n. -/
theorem no_coloring (c : Rn (n+1) → Label n) (h : Coloring c) : False := by
  have r : LocalZero n (faces (count c n)) := by
    intro D a b
    obtain ⟨ε,p,z⟩ := h.localize D a b
    refine ⟨ε,p,?_⟩
    intro l d v s
    rw [count,faces_pull,pull]
    exact (z l v s).vanish (by rw [List.length_map,d]; omega)
  obtain ⟨t,a,b⟩ := ((h.odd_count (Nat.lt_succ_self n)).and
    (local_fan (Nat.lt_succ_self n) r)).exists
  exact one_ne_zero (a.symm.trans b)

end Sphere
end Chirp
#print axioms Chirp.Sphere.Coloring.equator
#print axioms Chirp.Sphere.Coloring.odd_count
#print axioms Chirp.Sphere.no_coloring
