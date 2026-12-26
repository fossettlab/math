import CausalSeed
import CausalGram

open Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Causal
open ContinuousLinearMap Expansion Paths Counts
open scoped ComplexConjugate
local notation "δ₀" => impulse 0
variable {M N n H : ℕ} {ρ τ : ℝ} {h : ℕ → ℂ}

variable {t : ℝ} {L U V E : Op} {d : ℕ}

theorem make_pair (pad : ∀ j, M < j → h j = 0) {w : Signal M}
    (s : Short (kernel M h) t d (put behind w)) :
    Pair (kernel M h) (poly ahead (hankel M h w)) (poly behind w) t := by
  refine ⟨kernel_laurent _ _,poly_laurent _ _,poly_laurent _ _,?_,?_,?_,?_⟩
  · rw [poly_delta]; exact put_ahead _
  · rw [poly_delta]; exact put_behind _
  · rw [sub_apply,comp_apply,poly_delta,poly_delta,← padded_vec pad,cross_apply,
      (put_behind w).fixed]
    exact P_tail _
  · have a := s.eigen
    unfold Eigen at a
    rw [padded_vec pad,cross_adjoint,(put_ahead _).fixed] at a
    rw [sub_apply,comp_apply,smul_apply,poly_delta,poly_delta,scale,← a]
    exact Q_tail _

/-- Shifting a column of the approximating cut one step to the right,
then applying V, returns it to the past. -/
lemma Pair.return_past (p : Pair L U V t) (a : ∀ x, E (V x) = U x)
    (c : ∀ x, (L-E) (V x) = V ((L-E) x)) (x : Lattice) :
    Through (V (S 1 (cross (L-E) x))) 0 := by
  let y := (L-E) (Q x)
  have l : Through (V y) (-1) := by
    have h := ((p.left.comp p.inp).sub p.out).toPast p.residual (Q_past x)
    rw [sub_apply,comp_apply,add_zero] at h
    unfold y
    rw [← c,sub_apply,a]
    exact h
  have r : Through (V (y-P y)) (-1) := p.inp.toPast p.past (P_tail y)
  rw [map_sub] at r
  have b := l.sub r
  rw [sub_sub_cancel] at b
  rw [p.inp]
  exact b.shift 1

lemma Pair.back (p : Pair L U V t) {f : Lattice} (hf : From f 1)
    (s : Through (V f) 0) :
    adjoint (cross L) (U f) = scale t • V f := by
  have u : From (U f) 0 := (p.out.toFuture p.future hf).tighter (by norm_num)
  have e := ((p.left.adj.comp p.out).sub (p.inp.smul (scale t))).toFuture p.dual hf
  have r := (e.tighter (by norm_num : (1:ℤ) ≤ 1+1)).annihilated
  rw [sub_apply,comp_apply,smul_apply,map_sub,map_smul,s.fixed,sub_eq_zero] at r
  rw [cross_adjoint,u.fixed,r]

end Causal
end Chirp
#print axioms Chirp.Causal.make_pair
#print axioms Chirp.Causal.Pair.return_past
#print axioms Chirp.Causal.Pair.back
