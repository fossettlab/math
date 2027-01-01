import SphereFlip

open Set Filter Topology Module
open scoped Classical
noncomputable section
namespace Chirp
namespace Sphere

abbrev Label (n : ℕ) := Fin n × Bool
variable {n : ℕ} {l : List (Label n)}

def flip (x : Label n) : Label n := (x.1,!x.2)

def Coherent (l : List (Label n)) : Prop :=
  ∀ x ∈ l, ∀ y ∈ l, x.1 = y.1 → x = y

/-- Use the sign at the least occupied index. -/
def positive (l : List (Label n)) : Prop :=
  ∃ x ∈ l, x.2 = true ∧ ∀ y ∈ l, x.1 ≤ y.1

lemma positive_perm {l r : List (Label n)} (p : l.Perm r) : positive l ↔ positive r := by
  simp only [positive,p.mem_iff]

theorem Coherent.reverses (c : Coherent l) : Reverses flip positive l := by
  intro u e h
  constructor
  · rintro ⟨a,m,k,b⟩ ⟨y,s,t,d⟩
    obtain ⟨x,r,rfl⟩ := List.mem_map.mp m
    have f := c x (e r) y (e s) (le_antisymm
      (b (flip y) (List.mem_map_of_mem s)) (d x r))
    simp [flip,f,t] at k
  intro a
  have m : u.toFinset.Nonempty := by
    obtain ⟨y,b⟩ := List.exists_mem_of_ne_nil u h
    exact ⟨y,List.mem_toFinset.mpr b⟩
  obtain ⟨x,j,d⟩ := Finset.exists_min_image u.toFinset Prod.fst m
  have r := List.mem_toFinset.mp j
  have t : x.2 ≠ true := fun k => a ⟨x,r,k,fun y b => d y (List.mem_toFinset.mpr b)⟩
  refine ⟨flip x,List.mem_map_of_mem r,by simp [flip,t],?_⟩
  intro y b
  obtain ⟨z,l,rfl⟩ := List.mem_map.mp b
  exact d z (List.mem_toFinset.mpr l)

/-- A coherent list with more vertices than unsigned labels repeats a
signed label. Its alternating coboundary vanishes. -/
theorem Coherent.vanish (c : Coherent l) (h : n < l.length) :
    faces (mark positive n) l = 0 := by
  obtain ⟨s,a⟩ := mark_regular (@positive_perm n) n
  apply a.faces s
  intro f
  have u : (l.map Prod.fst).Nodup := List.Nodup.map_on c f
  have r := Finset.card_le_univ (l.map Prod.fst).toFinset
  rw [List.toFinset_card_of_nodup u,List.length_map,Fintype.card_fin] at r
  exact h.not_ge r

end Sphere
end Chirp
#print axioms Chirp.Sphere.Coherent.reverses
#print axioms Chirp.Sphere.Coherent.vanish
