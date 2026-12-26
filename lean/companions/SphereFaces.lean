import Antipodes
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

open Set Filter Topology Module
open scoped Classical
noncomputable section
namespace Chirp
namespace Sphere

/-- Work over two elements. A cochain is evaluated on lists of
vertices, including the empty face in dimension -1. -/
abbrev Bit := ZMod 2
abbrev Test (X : Type) := List X → Bit
variable {X Y : Type} {l r : List X}

lemma cancel (x : Bit) : x+x = 0 := by
  rw [← two_mul,show (2:Bit) = 0 by decide,zero_mul]

def cone (x : X) (f : Test X) : Test X := fun l => f (x::l)

def pull (h : X → Y) (f : Test Y) : Test X := fun l => f (l.map h)

/-- Sum the evaluations on all faces obtained by deleting one vertex. -/
def faces (f : Test X) : Test X
  | [] => 0
  | x::xs => f xs + faces (cone x f) xs

lemma faces_add (f g : Test X) : faces (f+g) = faces f + faces g := by
  funext l
  induction l generalizing f g with
  | nil => simp [faces]
  | cons a l ih =>
    have h : cone a (f+g) = cone a f + cone a g := rfl
    simp only [faces,h,ih,Pi.add_apply]
    abel

lemma faces_zero : faces (0 : Test X) = 0 := by
  funext l
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h : cone a (0 : Test X) = 0 := rfl
    rw [faces,h,ih]; exact zero_add _

lemma cone_faces (f : Test X) (x : X) : cone x (faces f) = f + faces (cone x f) := by
  funext l; rw [cone,faces]; rfl

theorem faces_twice (f : Test X) : faces (faces f) = 0 := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [faces,cone_faces,faces_add,Pi.add_apply,ih,Pi.zero_apply,add_zero,cancel]
    rfl

theorem faces_pull (h : X → Y) (f : Test Y) : faces (pull h f) = pull h (faces f) := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    have k : cone a (pull h f) = pull h (cone (h a) f) := rfl
    rw [faces,k,ih]
    simp [pull,faces]

lemma faces_vanish {f : Test X} (a : ∀ u : List X, u ⊆ l → u.length+1 = l.length → f u = 0) :
    faces f l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [faces,a l (by simp) rfl,zero_add]
    apply ih
    intro u b c
    apply a (x::u) (List.cons_subset_cons x b)
    simp [c]

lemma faces_agree {f g : Test X}
    (a : ∀ u : List X, u ⊆ l → u.length+1 = l.length → f u = g u) :
    faces f l = faces g l := by
  have h : faces (f+g) l = 0 := faces_vanish fun u e b => by
    rw [Pi.add_apply,a _ e b,cancel]
  rw [faces_add,Pi.add_apply] at h
  exact add_right_cancel (h.trans (cancel _).symm)

end Sphere
end Chirp
#print axioms Chirp.Sphere.faces_twice
#print axioms Chirp.Sphere.faces_pull
#print axioms Chirp.Sphere.faces_vanish
