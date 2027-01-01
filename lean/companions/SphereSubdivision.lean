import SphereFaces

open Set Filter Topology Module
open scoped Classical
noncomputable section
namespace Chirp
namespace Sphere
variable {X Y : Type} {l r : List X}

/-- Cone over the subdivided boundary. Fuel counts the dimensions
including the current face. -/
def cones (c : List X → X) : ℕ → Test X → Test X
  | 0, f => f
  | k+1, f => fun u => if u = [] then f [] else faces (cones c k (cone (c u) f)) u

def sd (c : List X → X) (f : Test X) : Test X := fun l => cones c l.length f l

variable (c : List X → X) (f g : Test X)

lemma cones_add (k : ℕ) : cones c k (f+g) = cones c k f + cones c k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    funext u
    have a : cone (c u) (f+g) = cone (c u) f + cone (c u) g := rfl
    simp only [cones,a,ih,faces_add,Pi.add_apply]
    split <;> rfl

lemma cones_faces (k : ℕ) : cones c (k+1) (faces f) = faces (cones c k f) := by
  induction k generalizing f with
  | zero =>
    funext u
    by_cases h : u = []
    · subst u; rfl
    simp [cones,h,cone_faces,faces_add,faces_twice]
  | succ k ih =>
    funext u
    by_cases h : u = []
    · subst u; simp [cones,faces]
    rw [cones]
    dsimp only
    rw [if_neg h,cone_faces,cones_add,faces_add,ih,faces_twice,Pi.add_apply,
      Pi.zero_apply,add_zero]

theorem sd_faces : sd c (faces f) = faces (sd c f) := by
  funext l
  cases l with
  | nil => rfl
  | cons x l =>
    change cones c (l.length+1) (faces f) (x::l) = _
    rw [cones_faces]
    apply faces_agree
    intro u _ h
    rw [List.length_cons,Nat.add_right_cancel_iff] at h
    rw [sd,h]

lemma sd_add : sd c (f+g) = sd c f + sd c g := by
  funext u
  exact congrFun (cones_add c f g u.length) u

lemma sd_cone (h : l ≠ []) : sd c f l = faces (sd c (cone (c l) f)) l := by
  cases l with
  | nil => contradiction
  | cons x l =>
    rw [sd,List.length_cons,cones]
    dsimp only
    rw [if_neg h]
    apply faces_agree
    intro u _ a
    rw [List.length_cons,Nat.add_right_cancel_iff] at a
    rw [sd,a]

theorem sd_pull (a : X → X) (h : ∀ u, c (u.map a) = a (c u)) :
    sd c (pull a f) = pull a (sd c f) := by
  have s (k : ℕ) : cones c k (pull a f) = pull a (cones c k f) := by
    induction k generalizing f with
    | zero => rfl
    | succ k ih =>
      funext u
      have e : cone (c u) (pull a f) = pull a (cone (a (c u)) f) := rfl
      rw [cones]
      dsimp only
      rw [e,ih,faces_pull]
      simp [pull,cones,h]
  funext u
  rw [sd,s,pull,pull,sd,List.length_map]

lemma sd_singleton (x : X) : sd c f [x] = f [c [x]] := by
  rw [sd_cone _ _ (by simp),faces,faces,add_zero]
  rfl

end Sphere
end Chirp
#print axioms Chirp.Sphere.sd_faces
#print axioms Chirp.Sphere.sd_add
#print axioms Chirp.Sphere.sd_pull
#print axioms Chirp.Sphere.sd_cone
