import EditBounds

open MeasureTheory Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
open Expansion

variable {U V X Y : Type}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
  {H p : ℕ} {a b g f d : ℝ}

/-- Replace both nearly isometric families. The bound keeps the unused
input dimension separate from the cost of the three finite-rank edits.
Only the input Gram error needs precision p+1. -/
theorem polar_assembly (A : X →ₗ[ℂ] Y) (M : U →ₗ[ℂ] V)
    (P : U →ₗ[ℂ] X) (Q : V →ₗ[ℂ] Y)
    (hh : 0 < H) (hP : finrank ℂ U ≤ finrank ℂ X) (hQ : finrank ℂ V ≤ finrank ℂ Y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ba : ∀ x, ‖A x‖ ≤ a * H * ‖x‖)
    (bm : ∀ x, ‖M x‖ ≤ b * ‖x‖)
    (gp : Edit H (p+1) g ((LinearMap.adjoint P).comp P - LinearMap.id))
    (gq : Edit H p f ((LinearMap.adjoint Q).comp Q - LinearMap.id))
    (col : Edit H p d (A.comp P - Q.comp M)) :
    ∃ (J : U →ₗᵢ[ℂ] X) (W : V →ₗᵢ[ℂ] Y) (K E : X →ₗ[ℂ] Y),
      A = embedded J W M + K + E ∧
      (finrank ℂ K.range : ℝ) ≤ (finrank ℂ X:ℝ) - finrank ℂ U +
        (d+g+f) * (Real.sqrt H+1) ∧
      ∀ x, ‖E x‖ ≤ (d + a*g + f*b) / (H:ℝ)^p * ‖x‖ := by
  obtain ⟨hg,R,r,s⟩ := gp
  obtain ⟨hf,L,l,t⟩ := gq
  obtain ⟨hd,F,m,w⟩ := col
  have i (x) (h : R x = 0) : ‖LinearMap.adjoint P (P x) - x‖ ≤ g/(H:ℝ)^(p+1)*‖x‖ := by
    simpa only [h,sub_zero,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.id_apply] using s x
  have o (x) (h : L x = 0) : ‖LinearMap.adjoint Q (Q x) - x‖ ≤ f/(H:ℝ)^p*‖x‖ := by
    simpa only [h,sub_zero,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.id_apply] using t x
  obtain ⟨J,W,K,E,eq,rank,norm⟩ := reduction A M P Q hP hQ R L F
    (e := g/(H:ℝ)^(p+1)) (f := f/(H:ℝ)^p) (d := d/(H:ℝ)^p)
    (mul_nonneg ha (by positivity)) hb (by positivity) (by positivity) (by positivity)
    ba bm i o w
  refine ⟨J,W,K,E,eq,?_,?_⟩
  · have e := (Nat.cast_le (α := ℝ)).mpr rank
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_sub hP] at e
    linarith
  intro x
  apply (norm x).trans_eq
  rw [pow_succ]
  field_simp


end Rect
end Chirp
#print axioms Chirp.Rect.polar_assembly
