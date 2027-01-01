import SphereAxes

open Set Filter Topology Module
open scoped Classical
noncomputable section
namespace Chirp
namespace Sphere
open Forecast
variable {N k : ℕ} {l : List (Rn N)}

/-- The local test need only vanish on sufficiently small simplices in
each compact patch disjoint from the origin. The mesh threshold can
depend on the patch. -/
def LocalZero (k : ℕ) (f : Test (Rn N)) : Prop :=
  ∀ D : Set (Rn N), IsCompact D → (0 : Rn N) ∉ D →
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : List (Rn N), u.length = k+1 →
      (∀ x ∈ u, x ∈ D) → Small u ε → f u = 0

theorem local_fan {f : Test (Rn N)} (e : k < N) (h : LocalZero k f) :
    ∀ᶠ t in atTop, fan (axis N) k (refineN t f) = 0 := by
  apply fan_eventual e
  intro l hl
  obtain ⟨d,p,r⟩ := hl
  let D := Metric.closedBall (0 : Rn N) 1 ∩ {x | p x = 1}
  have a : IsCompact D := (isCompact_closedBall _ _).inter_right
    (isClosed_eq p.continuous_of_finiteDimensional continuous_const)
  have b : Convex ℝ D := by
    apply (convex_closedBall _ _).inter
    intro x hx y hy s t _ _ st
    change p x = 1 at hx
    change p y = 1 at hy
    change p _ = 1
    rw [map_add,map_smul,map_smul,hx,hy,smul_eq_mul,smul_eq_mul,mul_one,mul_one,st]
  have c : ∀ x ∈ l, x ∈ D := fun x m => ⟨by simpa using (r x m).1,(r x m).2.1⟩
  have s : Small l 2 := by
    intro x m y n
    apply (dist_le_norm_add_norm x y).trans
    linarith [(r x m).1,(r y n).1]
  obtain ⟨ε,hε,z⟩ := h D a (by simp [D])
  have q : 0 < N := by omega
  have j := ratio_bounds q
  have u := (tendsto_pow_atTop_nhds_zero_of_lt_one j.1 j.2).mul_const 2
  rw [zero_mul] at u
  filter_upwards [u.eventually (gt_mem_nhds hε)] with t ht
  apply mesh f q t (by norm_num : (0:ℝ) ≤ 2) b (by omega) c s
  exact fun w m v g => z w (m.trans d) v (fun x i y j => (g x i y j).trans (le_of_lt ht))

theorem local_equal {f g : Test (Rn N)} (e : k < N) (h : LocalZero k (f+g)) :
    ∀ᶠ t in atTop, fan (axis N) k (refineN t f) = fan (axis N) k (refineN t g) := by
  filter_upwards [local_fan e h] with t b
  rw [refine_add,fan_add] at b
  exact add_right_cancel (b.trans (cancel _).symm)

end Sphere
end Chirp
#print axioms Chirp.Sphere.local_fan
#print axioms Chirp.Sphere.local_equal
