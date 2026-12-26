import CausalStrict

open Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Causal
open ContinuousLinearMap Expansion Paths Counts
open scoped ComplexConjugate
local notation "δ₀" => impulse 0
variable {M N n H : ℕ} {ρ τ : ℝ} {h : ℕ → ℂ}
variable {t : ℝ} {U E : Op} {d : ℕ}

abbrev states (T : Op) := LinearMap.range (cross T).toLinearMap

/-- Finite dimensionality is essential since finrank alone would allow
an infinite-dimensional range. -/
def RankAtMost (T : Op) (n : ℕ) : Prop :=
  FiniteDimensional ℂ (states T) ∧ finrank ℂ (states T) ≤ n

lemma range_future (T : Op) (y : states T) : From y.val 0 := by
  obtain ⟨x,h⟩ := y.property
  rw [← h]
  exact P_future _

/-- The range of the approximant embeds in a subspace on which the
original finite matrix has strictly larger gain than t. -/
theorem range_rank (pad : ∀ j, M < j → h j = 0) {w : Signal M}
    (p : Pair (kernel M h) U (poly behind w) t) (ht : 0 ≤ t)
    (q : Short (kernel M h) t d (put behind w)) (dm : d ≤ M)
    (e : Laurent E) (a : ∀ x, E (poly behind w x) = U x)
    (b : (hankel M h).singularValues n ≤ t) : RankAtMost (kernel M h-E) n := by
  let K := kernel M h-E
  let V := poly behind w
  let J := (get (@behind M)).comp ((V.comp (S 1)).toLinearMap.comp (states K).subtype)
  have hK : Laurent K := p.left.sub e
  have f (y : states K) : From (S 1 y.val) 1 := (range_future K y).shift 1
  have g (y : states K) : Through (V (S 1 y.val)) 0 := by
    obtain ⟨x,hx⟩ := y.property
    rw [← hx]
    exact p.return_past a (hK.poly_comm _ _) x
  have s : Short (kernel M h) t d (V δ₀) := by rw [show V δ₀ = _ from poly_delta _ _]; exact q
  have c (y : states K) : put behind (J y) = V (S 1 y.val) ∧
      (V (S 1 y.val) ≠ 0 → t*‖J y‖ < ‖hankel M h (J y)‖) :=
    finite_strict pad p ht s dm (f y) (g y)
  have i : Function.Injective J := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    have u : w ≠ 0 := by
      intro h
      exact q.ne (by rw [h,map_zero])
    have l := (c y).1.symm
    rw [hy,map_zero] at l
    have r := congrArg norm (poly_cancel behind_inj u (f y) l)
    rw [shift_norm,norm_zero] at r
    exact Subtype.ext (norm_eq_zero.mp r)
  refine ⟨Module.Finite.of_injective J i,?_⟩
  have l := count_subspace (hankel M h) ht J.range (by
    rintro _ ⟨y,rfl⟩ nz
    apply (c y).2
    intro z
    have u := (c y).1
    rw [z] at u
    have r := congrArg norm u
    rw [put_norm _ behind_inj,norm_zero] at r
    exact nz (norm_eq_zero.mp r))
  rw [LinearMap.finrank_range_of_inj i] at l
  exact l.trans (not_lt.mp fun h => b.not_gt ((Paths.gt_iff _ ht).mpr h))

end Causal
end Chirp
#print axioms Chirp.Causal.range_rank
