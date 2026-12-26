import SphereParity

open Set Filter Topology Module
open scoped Classical
noncomputable section
namespace Chirp
namespace Sphere
variable {X Y : Type} {l r : List X}

def Reverses (g : X → X) (side : List X → Prop) (l : List X) : Prop :=
  ∀ u : List X, u ⊆ l → u ≠ [] → (side (u.map g) ↔ ¬ side u)

variable {g : X → X} {side : List X → Prop}

lemma mark_step (h : Reverses g side l) {k : ℕ}
    (e : faces (mark side k) (l.map g) = faces (mark side k) l) :
    mark side (k+1) l + pull g (mark side (k+1)) l = faces (mark side k) l := by
  by_cases r : l = []
  · simp [r,pull,mark,faces]
  simp only [pull,mark,e,h l (List.Subset.refl _) r]
  by_cases b : side l <;> simp [b]

theorem mark_flip (h : Reverses g side l) (k : ℕ) :
    mark side (k+1) l + pull g (mark side (k+1)) l = faces (mark side k) l := by
  apply mark_step h
  change pull g (faces (mark side k)) l = _
  rw [← faces_pull]
  induction k generalizing l with
  | zero =>
    have a : pull g (mark side 0) = mark side 0 := by
      funext u; simp [pull,mark]
    rw [a]
  | succ k ih =>
    have d : faces (mark side (k+1) + pull g (mark side (k+1))) l =
        faces (faces (mark side k)) l := by
      apply faces_agree
      intro u e _
      have t : Reverses g side u := fun v a => h v (List.Subset.trans a e)
      have q := ih t
      rw [faces_pull] at q
      exact mark_step t q
    rw [faces_twice,faces_add,Pi.add_apply,Pi.zero_apply] at d
    exact add_left_cancel (d.trans (cancel _).symm)

end Sphere
end Chirp
#print axioms Chirp.Sphere.mark_flip
