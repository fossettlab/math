import SphereFan

open Set Filter Topology Module
open scoped Classical
noncomputable section
namespace Chirp
namespace Sphere
open Forecast
variable {N k : ℕ} {l : List (Rn N)}

def axis (N k : ℕ) : Rn N :=
  if e : k < N then EuclideanSpace.single ⟨k,e⟩ (1:ℝ) else 0

lemma axis_norm (e : k < N) : ‖axis N k‖ = 1 := by simp [axis,e]

lemma axis_at (e : k < N) (i : Fin N) :
    axis N k i = if i.val = k then 1 else 0 := by
  simp [axis,e,Fin.ext_iff]

def proj (i : Fin N) : Rn N →ₗ[ℝ] ℝ :=
  PiLp.projₗ 2 (β := fun _ : Fin N => ℝ) i

/-- A simplex on signed coordinate axes is contained in an affine
hyperplane avoiding zero. Unused coordinates remain zero. -/
def Face (k : ℕ) (l : List (Rn N)) : Prop :=
  l.length = k+1 ∧ ∃ p : Rn N →ₗ[ℝ] ℝ, ∀ x ∈ l,
    ‖x‖ ≤ 1 ∧ p x = 1 ∧ ∀ i : Fin N, k < i.val → x i = 0

lemma Face.neg (h : Face k l) : Face k (l.map Neg.neg) := by
  obtain ⟨a,p,s⟩ := h
  refine ⟨by simpa using a,-p,?_⟩
  intro y hy
  obtain ⟨x,e,rfl⟩ := List.mem_map.mp hy
  obtain ⟨b,c,d⟩ := s x e
  exact ⟨by simpa using b,by simp [c],fun i r => by simp [d i r]⟩

lemma Face.cons (h : Face k l) (e : k+1 < N) : Face (k+1) (axis N (k+1)::l) := by
  obtain ⟨a,p,s⟩ := h
  let j : Fin N := ⟨k+1,e⟩
  let z := axis N (k+1)
  refine ⟨by simp [a],p + (1-p z) • proj j,?_⟩
  intro x hx
  change ‖x‖ ≤ 1 ∧ p x + (1-p z) * x j = 1 ∧ _
  rcases List.mem_cons.mp hx with rfl|b
  · refine ⟨(axis_norm e).le,?_,fun i r => ?_⟩
    · rw [axis_at e j,if_pos rfl,mul_one]
      unfold z
      ring
    rw [axis_at e,if_neg (by omega)]
  obtain ⟨u,v,w⟩ := s _ b
  exact ⟨u,by rw [v,w j (by simp [j]),mul_zero,add_zero],fun i r => w i (by omega)⟩

lemma face_singleton (e : 0 < N) : Face 0 [axis N 0] := by
  refine ⟨rfl,proj ⟨0,e⟩,?_⟩
  intro x hx
  rw [List.mem_singleton] at hx
  subst x
  refine ⟨(axis_norm e).le,?_,fun i r => ?_⟩
  · change axis N 0 ⟨0,e⟩ = 1
    rw [axis_at e,if_pos rfl]
  rw [axis_at e,if_neg (by omega)]

theorem fan_eventual {F : ℕ → Test (Rn N)} (e : k < N)
    (z : ∀ l : List (Rn N), Face k l → ∀ᶠ t in atTop, F t l = 0) :
    ∀ᶠ t in atTop, fan (axis N) k (F t) = 0 := by
  induction k generalizing F with
  | zero => exact z _ (face_singleton e)
  | succ k ih =>
    simp only [fan]
    apply ih (by omega)
    intro l h
    filter_upwards [z _ (h.cons e),z _ (h.neg.cons e)] with t a b
    exact (congrArg₂ (· + ·) a b).trans (zero_add _)

end Sphere
end Chirp
#print axioms Chirp.Sphere.Face.neg
#print axioms Chirp.Sphere.Face.cons
#print axioms Chirp.Sphere.fan_eventual
