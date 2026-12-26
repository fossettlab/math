import SphereMesh

open Set Filter Topology Module
open scoped Classical
noncomputable section
namespace Chirp
namespace Sphere

variable {X : Type} [NormedAddCommGroup X] (v : ℕ → X) (f g : Test X)

def sides (f : Test X) := f + pull Neg.neg f

/-- The positive hemisphere is the cone over the two hemispheres
of the equator. Start in dimension zero at a single point. -/
def fan : ℕ → Test X → Bit
  | 0, f => f [v 0]
  | k+1, f => fan k (sides (cone (v (k+1)) f))

lemma sides_add : sides (f+g) = sides f + sides g := by
  funext l
  simp only [sides,pull,Pi.add_apply]
  abel

lemma faces_sides : faces (sides f) = sides (faces f) := by
  rw [sides,faces_add,faces_pull]; rfl

lemma sides_twice : sides (sides f) = 0 := by
  funext l
  simp only [sides,Pi.add_apply,pull,List.map_map,Function.comp_def,neg_neg]
  rw [show l.map (fun x => x) = l by simp,add_comm (f (l.map Neg.neg)),cancel]
  rfl

lemma fan_zero (k : ℕ) : fan v k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fan,show sides (cone (v (k+1)) 0) = 0 by funext l; exact zero_add (0 : Bit),ih]

lemma fan_add (k : ℕ) : fan v k (f+g) = fan v k f + fan v k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    have e : cone (v (k+1)) (f+g) = cone (v (k+1)) f + cone (v (k+1)) g := rfl
    rw [fan,e,sides_add,ih]
    rfl

theorem fan_faces (k : ℕ) : fan v (k+1) (faces f) = fan v k (sides f) := by
  induction k generalizing f with
  | zero =>
    rw [fan.eq_2,cone_faces,sides_add,← faces_sides,fan_add]
    simp [fan,faces,sides,pull,cancel]
  | succ k ih =>
    rw [fan,cone_faces,sides_add,← faces_sides,fan_add,ih (sides _),sides_twice,fan_zero,add_zero]

variable [NormedSpace ℝ X]

lemma refine_add (t : ℕ) : refineN t (f+g) = refineN t f + refineN t g := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold refineN at *
    rw [Function.iterate_succ_apply',ih,sd_add,Function.iterate_succ_apply',
      Function.iterate_succ_apply']

lemma refine_sides (t : ℕ) : refineN t (sides f) = sides (refineN t f) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold refineN at *
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',sides,sd_add,
      sd_pull _ _ _ center_neg]
    rfl

lemma refine_faces (t : ℕ) : refineN t (faces f) = faces (refineN t f) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold refineN at *
    rw [Function.iterate_succ_apply',ih,sd_faces,Function.iterate_succ_apply']

theorem refined_boundary (k t : ℕ) :
    fan v (k+1) (refineN t (faces f)) = fan v k (refineN t (sides f)) := by
  rw [refine_faces,fan_faces,refine_sides]

theorem refined_point (t : ℕ) : fan v 0 (refineN t f) = f [v 0] := by
  rw [fan]
  unfold refineN
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',sd_singleton,center_one,ih]

end Sphere
end Chirp
#print axioms Chirp.Sphere.fan_faces
#print axioms Chirp.Sphere.refine_faces
#print axioms Chirp.Sphere.refined_boundary
#print axioms Chirp.Sphere.refined_point
