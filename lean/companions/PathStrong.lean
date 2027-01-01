import PathCoordinates

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast

/-- There are m = n+1 common labels. Exterior labels are allowed on both sides. -/
structure Shape (I O : Finset ℤ) (n : ℕ) : Prop where
  nonneg : ∀ i ∈ I, 0 ≤ i
  last : ∀ i ∈ O, i ≤ (n:ℤ)
  input : ∀ i : ℤ, 0 ≤ i → i ≤ n → i ∈ I
  output : ∀ i : ℤ, 0 ≤ i → i ≤ n → i ∈ O

namespace Shape
variable {I O : Finset ℤ} {n k : ℕ} {g d z : ℂ} (S : Shape I O n)

include S

theorem common : I ∩ O = segment (n+1) := by
  ext i
  rw [Finset.mem_inter,mem_seg]
  refine ⟨fun h => ⟨S.nonneg i h.1,?_⟩,fun h =>
    ⟨S.input i h.1 (by omega),S.output i h.1 (by omega)⟩⟩
  have := S.last i h.2
  omega

lemma place {r : ℕ} (h : r ≤ n+1) :
    Function.Injective (stepMap (segment r) I 0) := by
  have a (i) (hi : i ∈ segment r) : i+0 ∈ I := by
    have := mem_seg.mp hi
    apply S.input <;> omega
  exact Function.LeftInverse.injective (fun x => back_step 0 a x :
    Function.LeftInverse (stepMap I (segment r) (-0)) (stepMap (segment r) I 0))

lemma shift_norm (x : Coeff (segment n)) :
    ‖stepMap I O 1 (stepMap (segment n) I 0 x)‖ = ‖stepMap (segment n) I 0 x‖ := by
  have a (i) (hi : i ∈ segment n) : i+0 ∈ I := by
    have := mem_seg.mp hi
    apply S.input <;> omega
  have b (i) (hi : i ∈ segment n) : i+1 ∈ O := by
    have := mem_seg.mp hi
    apply S.output <;> omega
  have eq : stepMap I O 1 (stepMap (segment n) I 0 x) = stepMap (segment n) O 1 x := by
    ext i
    rw [step_coord,step_coord]
    by_cases h : i.val-1 ∈ I
    · rw [get _ h,step_coord,sub_zero]
    have no : i.val-1 ∉ segment n := fun e => h (by simpa using a _ e)
    rw [off _ h,off _ no]
  rw [eq,isometric_step 1 b,isometric_step 0 a]

/-- A perturbation of a partial shift. The constant is one, including
when the backward step meets an exterior label. -/
theorem strong_bound (k : ℕ) (g d z : ℂ) {i : ℕ} (hi : i < n) :
    |(rectanglePath I O k g d z).singularValues i - ‖g‖| ≤ ‖d‖+‖z‖ := by
  let A := rectanglePath I O k g d z
  rw [abs_le,neg_le_sub_iff_le_add,sub_le_iff_le_add]
  constructor
  · rw [← sub_le_iff_le_add]
    apply lower A (stepMap (segment n) I 0) (S.place (by omega)) (by rwa [seg_dim])
    intro x
    let y := stepMap (segment n) I 0 x
    have e := norm_sub_le (A y) (d • stepMap I O 0 y + z • stepMap I O (-(k:ℤ)) y)
    have eq : A y - (d • stepMap I O 0 y + z • stepMap I O (-(k:ℤ)) y) =
        g • stepMap I O 1 y := by
      simp only [A,rectanglePath,LinearMap.add_apply,LinearMap.smul_apply]
      abel
    rw [eq,norm_smul,show ‖stepMap I O 1 y‖ = ‖y‖ from S.shift_norm x] at e
    have t := norm_add_le (d • stepMap I O 0 y) (z • stepMap I O (-(k:ℤ)) y)
    rw [norm_smul,norm_smul] at t
    change _ * ‖y‖ ≤ ‖A y‖
    linarith [mul_le_mul_of_nonneg_left (step_bound I O 0 y) (norm_nonneg d),
      mul_le_mul_of_nonneg_left (step_bound I O (-(k:ℤ)) y) (norm_nonneg z)]
  · apply upper A (0 : Coeff I →ₗ[ℂ] Coeff (segment 0)) (by rw [seg_dim]; omega)
      (by positivity)
    intro x _
    exact (rectangle_bound _ _ _ _ _ _ x).trans_eq (by ring)

end Shape

end Paths
end Chirp
#print axioms Chirp.Paths.Shape.common
#print axioms Chirp.Paths.Shape.shift_norm
#print axioms Chirp.Paths.Shape.strong_bound
