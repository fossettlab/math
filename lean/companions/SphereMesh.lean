import SphereCenter

open Set Filter Topology Module
open scoped Classical
noncomputable section
namespace Chirp
namespace Sphere
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {l : List X} {R : ℝ} {N : ℕ} {D : Set X}

omit [NormedSpace ℝ X] in
lemma Small.cons {x : X} (s : Small l R) (r : 0 ≤ R)
    (h : ∀ y ∈ l, dist y x ≤ R) : Small (x::l) R := by
  intro y hy z hz
  rcases List.mem_cons.mp hy with e|e <;> rcases List.mem_cons.mp hz with b|b
  · simpa [e,b] using r
  · rw [e,dist_comm]; exact h z b
  · rw [b]; exact h y e
  · exact s y e z b

/-- One subdivision in a convex patch. In the recursive call, restrict
the patch to the closed ball about the new vertex. -/
theorem sd_zero (f : Test X) (q : 0 < N) (r : 0 ≤ R)
    (a : Convex ℝ D) (d : l.length ≤ N) (v : ∀ x ∈ l, x ∈ D) (s : Small l R)
    (z : ∀ u : List X, u.length = l.length → (∀ x ∈ u, x ∈ D) →
      Small u (ratio N*R) → f u = 0) : sd center f l = 0 := by
  induction l using WellFounded.induction (measure List.length).wf generalizing f D with
  | h l ih =>
    by_cases p : l = []
    · subst l
      exact z [] rfl v (by simp [Small])
    rw [sd_cone _ _ p]
    have b := center_mem a p v
    apply faces_vanish
    intro u e k
    apply ih u (by change u.length < l.length; omega) (cone (center l) f)
      (a.inter (convex_closedBall (center l) (ratio N*R))) (by omega)
      (fun x m => ⟨v x (e m),center_dist s r d (e m)⟩)
      (fun x m y n => s x (e m) y (e n))
    intro w j t g
    apply z (center l::w) (by simp [j,k])
    · intro x hx
      rcases List.mem_cons.mp hx with hx|hx
      · exact hx.symm ▸ b
      · exact (t x hx).1
    exact g.cons (mul_nonneg (ratio_bounds q).1 r) (fun x m => (t x m).2)

def refineN (n : ℕ) (f : Test X) := (sd center)^[n] f

theorem mesh (f : Test X) (q : 0 < N) (t : ℕ) (r : 0 ≤ R)
    (a : Convex ℝ D) (d : l.length ≤ N) (v : ∀ x ∈ l, x ∈ D) (s : Small l R)
    (z : ∀ u : List X, u.length = l.length → (∀ x ∈ u, x ∈ D) →
      Small u (ratio N^t*R) → f u = 0) : refineN t f l = 0 := by
  induction t generalizing R l with
  | zero => exact z l rfl v (by simpa using s)
  | succ t ih =>
    rw [refineN,Function.iterate_succ_apply']
    apply sd_zero _ q r a d v s
    intro u e w g
    apply ih (mul_nonneg (ratio_bounds q).1 r) (by omega) w g
    intro p h i b
    apply z p (h.trans e) i
    rwa [pow_succ,mul_assoc]

end Sphere
end Chirp
#print axioms Chirp.Sphere.sd_zero
#print axioms Chirp.Sphere.mesh
