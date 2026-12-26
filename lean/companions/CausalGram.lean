import CausalExtension
import CausalSupport

open Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Causal
open ContinuousLinearMap
open scoped ComplexConjugate
local notation "δ₀" => impulse 0

def scale (t : ℝ) : ℂ := ((t^2:ℝ):ℂ)
lemma scale_conj (t : ℝ) : conj (scale t) = scale t := Complex.conj_ofReal _

/-- The two residuals of the singular vector equations lie strictly
on opposite sides of the cut. -/
structure Pair (L U V : Op) (t : ℝ) : Prop where
  left : Laurent L
  out : Laurent U
  inp : Laurent V
  future : From (U δ₀) 0
  past : Through (V δ₀) 0
  residual : Through ((L.comp V - U) δ₀) (-1)
  dual : From (((adjoint L).comp U - scale t • V) δ₀) 1

variable {L U V : Op} {t : ℝ}

lemma gram_identity (L U V : Op) (t : ℝ) :
    (adjoint U).comp U - scale t • (adjoint V).comp V =
    (adjoint ((adjoint L).comp U - scale t • V)).comp V -
      (adjoint U).comp (L.comp V - U) := by
  rw [map_sub,adjoint_comp,adjoint_adjoint,map_smulₛₗ]
  apply ContinuousLinearMap.ext
  intro x
  simp only [comp_apply,sub_apply,smul_apply,map_sub,scale_conj]
  abel

theorem Pair.gram (p : Pair L U V t) :
    (adjoint U).comp U = scale t • (adjoint V).comp V := by
  apply sub_eq_zero.mp
  have g := (p.out.adj.comp p.out).sub ((p.inp.adj.comp p.inp).smul (scale t))
  apply g.rigidity
  · rw [map_sub,adjoint_comp,adjoint_adjoint,map_smulₛₗ,adjoint_comp,adjoint_adjoint]
    simp only [scale_conj]
  rw [gram_identity,sub_apply,comp_apply,comp_apply]
  have d := (p.left.adj.comp p.out).sub (p.inp.smul (scale t))
  apply Through.sub
  · exact d.adj.toPast (d.adj_past p.dual) p.past
  · exact p.out.adj.toPast (p.out.adj_past p.future) p.residual

theorem Pair.norm (p : Pair L U V t) (ht : 0 ≤ t) (x : Lattice) :
    ‖U x‖ = t*‖V x‖ := by
  have h : ⟪U x,U x⟫_ℂ = scale t * ⟪V x,V x⟫_ℂ := by
    rw [← adjoint_inner_right,← adjoint_inner_right (A := V)]
    have e := DFunLike.congr_fun p.gram x
    rw [comp_apply,smul_apply,comp_apply] at e
    rw [e,inner_smul_right]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ),h]
  exact RCLike.re_ofReal_mul _ _

theorem Pair.error (p : Pair L U V t) (ht : 0 ≤ t) :
    ∃ E : Op, Laurent E ∧ (∀ y, ‖E y‖ ≤ t*‖y‖) ∧ ∀ x, E (V x) = U x :=
  factor p.out p.inp ht fun x => (p.norm ht x).le

end Causal
end Chirp
#print axioms Chirp.Causal.gram_identity
#print axioms Chirp.Causal.Pair.gram
#print axioms Chirp.Causal.Pair.norm
#print axioms Chirp.Causal.Pair.error
