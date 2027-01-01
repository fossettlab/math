import SphereFaces

open Set Filter Topology Module
open scoped Classical
noncomputable section
namespace Chirp
namespace Sphere
variable {X Y : Type} {l r : List X}

def Sym (f : Test X) : Prop := ∀ {u v : List X}, u.Perm v → f u = f v
def Alternating (f : Test X) : Prop := ∀ u, ¬u.Nodup → f u = 0

variable {f : Test X}

lemma Sym.prepend (a : Sym f) (x : X) : Sym (Sphere.cone x f) := by
  intro u v e
  exact a (e.cons x)

theorem Sym.faces (a : Sym f) : Sym (Sphere.faces f) := by
  intro u v p
  induction p generalizing f with
  | nil => rfl
  | cons x p ih =>
    rw [Sphere.faces,Sphere.faces,a p,ih (a.prepend x)]
  | swap x y u =>
    have h : cone x (cone y f) = cone y (cone x f) := by
      funext l; exact a (List.Perm.swap x y l)
    rw [Sphere.faces,Sphere.faces,Sphere.faces,Sphere.faces,h]
    unfold cone
    abel
  | trans _ _ i j => exact (i a).trans (j a)

theorem Alternating.faces (a : Alternating f) (b : Sym f) : Alternating (Sphere.faces f) := by
  intro u
  induction u generalizing f with
  | nil => simp
  | cons x u ih =>
    intro e
    by_cases t : x ∈ u
    · let v := u.erase x
      have q : u.Perm (x::v) := List.perm_cons_erase t
      have z : cone x (cone x f) = 0 := by
        funext l
        exact a (x::x::l) (by simp)
      rw [b.faces (q.cons x),Sphere.faces,Sphere.faces,z,faces_zero,Pi.zero_apply,add_zero]
      exact cancel _
    have c : ¬u.Nodup := by simpa [t] using e
    have d : Alternating (cone x f) := fun l h => a (x::l) (by simp [h])
    rw [Sphere.faces,a u c,ih d (b.prepend x) c,zero_add]

/-- Start with the empty face. At each step keep the coboundary on
the chosen half of the nonempty simplices. -/
def mark (side : List X → Prop) : ℕ → Test X
  | 0 => fun l => if l = [] then 1 else 0
  | k+1 => fun l => if side l then faces (mark side k) l else 0

theorem mark_regular {side : List X → Prop} (s : ∀ {u v : List X}, u.Perm v → (side u ↔ side v))
    (n : ℕ) : Sym (mark side n) ∧ Alternating (mark side n) := by
  induction n with
  | zero =>
    constructor
    · intro u v p
      have e : u = [] ↔ v = [] := by
        rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff,p.length_eq]
      simp only [mark,e]
    · intro u a
      exact if_neg (by rintro rfl; simp at a)
  | succ n ih =>
    constructor
    · intro u v p
      simp only [mark,s p,Sym.faces ih.1 p]
    · intro u a
      simp only [mark,ih.2.faces ih.1 u a,ite_self]

end Sphere
end Chirp
#print axioms Chirp.Sphere.Sym.faces
#print axioms Chirp.Sphere.Alternating.faces
#print axioms Chirp.Sphere.mark_regular
