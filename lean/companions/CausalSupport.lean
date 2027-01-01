import CausalShift

open Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Causal
open ContinuousLinearMap
open scoped ComplexConjugate
local notation "δ₀" => impulse 0

/-- Closed one-sided support bounds, both allowing time zero. -/
def From (x : Lattice) (b : ℤ) := ∀ i, i < b → x i = 0
def Through (x : Lattice) (b : ℤ) := ∀ i, b < i → x i = 0

variable {x y : Lattice} {a b : ℤ} {T : Op}

lemma disjoint_inner (h : Through x a) (g : From y b) (l : a < b) :
    ⟪x,y⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum]
  rw [← tsum_zero (β := ℤ) (α := ℂ)]
  apply tsum_congr
  intro i
  rcases lt_or_ge a i with e|e
  · rw [h i e,inner_zero_left]
  · rw [g i (e.trans_lt l),inner_zero_right]

lemma From.shift (h : From x a) (k : ℤ) : From (S k x) (a+k) :=
  fun i e => h (i-k) (by omega)

lemma Through.shift (h : Through x a) (k : ℤ) : Through (S k x) (a+k) :=
  fun i e => h (i-k) (by omega)

lemma Through.sub (h : Through x a) (g : Through y a) : Through (x-y) a := by
  intro i e
  change x i - y i = 0
  rw [h _ e,g _ e,sub_zero]

lemma Through.tighter (h : Through x a) (e : a ≤ b) : Through x b :=
  fun _ z => h _ (e.trans_lt z)

lemma From.tighter (h : From x a) (e : b ≤ a) : From x b :=
  fun _ z => h _ (z.trans_le e)

theorem Laurent.toFuture (t : Laurent T) (h : From (T δ₀) a) (g : From x b) :
    From (T x) (a+b) := by
  intro i e
  rw [← inner_delta,← adjoint_inner_left]
  apply disjoint_inner (a := i-a) _ g (by omega)
  intro j f
  rw [t.reflect,h _ (by omega),map_zero]

theorem Laurent.toPast (t : Laurent T) (h : Through (T δ₀) a) (g : Through x b) :
    Through (T x) (a+b) := by
  intro i e
  rw [← inner_delta,← adjoint_inner_left,← inner_conj_symm]
  suffices ⟪x,adjoint T (impulse i)⟫_ℂ = 0 by rw [this,map_zero]
  apply disjoint_inner (b := i-a) g _ (by omega)
  intro j f
  rw [t.reflect,h _ (by omega),map_zero]

lemma Laurent.adj_past (t : Laurent T) (h : From (T δ₀) a) :
    Through (adjoint T δ₀) (-a) := by
  intro i e
  rw [t.reflect,h _ (by omega),map_zero]

theorem Laurent.zero (t : Laurent T) (h : T δ₀ = 0) : T = 0 := by
  apply ContinuousLinearMap.ext
  intro z
  apply lp.ext
  funext i
  have e : adjoint T (impulse i) = 0 := by
    apply lp.ext
    funext j
    simp [t.reflect,h]
  rw [← inner_delta i (T z),← adjoint_inner_left,e,inner_zero_left]
  rfl

/-- A self-adjoint Laurent operator with only strictly negative
coefficients vanishes. -/
theorem Laurent.rigidity (t : Laurent T) (s : adjoint T = T)
    (h : Through (T δ₀) (-1)) : T = 0 := by
  apply t.zero
  apply lp.ext
  funext i
  change T δ₀ i = 0
  by_cases f : -1 < i
  · exact h i f
  rw [← s,t.reflect,h _ (by omega),map_zero]

end Causal
end Chirp
#print axioms Chirp.Causal.Laurent.toFuture
#print axioms Chirp.Causal.Laurent.toPast
#print axioms Chirp.Causal.Laurent.rigidity
