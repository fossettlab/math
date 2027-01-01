import CausalPadding

open Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Causal
open ContinuousLinearMap Expansion Paths Counts
open scoped ComplexConjugate
local notation "δ₀" => impulse 0
variable {M N n H : ℕ} {ρ τ : ℝ} {h : ℕ → ℂ}

def Eigen (L : Op) (t : ℝ) (x : Lattice) : Prop :=
  adjoint (cross L) (cross L x) = ((t^2:ℝ):ℂ) • x

lemma padded_vec (pad : ∀ d, M < d → h d = 0) (x : Signal M) :
    cross (kernel M h) (put behind x) = put ahead (hankel M h x) := by
  rw [padded pad,get_put x behind_inj]

lemma padded_adj (pad : ∀ d, M < d → h d = 0) (y : Signal M) :
    adjoint (cross (kernel M h)) (put ahead y) =
      put behind (LinearMap.adjoint (hankel M h) y) := by
  apply ext_inner_right ℂ
  intro x
  rw [adjoint_inner_left,padded pad,put_inner,put_inner,get_put _ ahead_inj,
    LinearMap.adjoint_inner_left]

/-- At a tie, use the shortest supported right singular vector. -/
structure Short (L : Op) (t : ℝ) (d : ℕ) (x : Lattice) : Prop where
  ne : x ≠ 0
  start : From x (1-d)
  eigen : Eigen L t x
  shorter : ∀ y, Through y 0 → From y (2-d) → Eigen L t y → y = 0

lemma exists_eigen (pad : ∀ d, M < d → h d = 0) (ht : 0 < (hankel M h).singularValues n) :
    ∃ x : Signal M, put behind x ≠ 0 ∧
      Eigen (kernel M h) ((hankel M h).singularValues n) (put behind x) := by
  let A := hankel M h
  have hn : n < finrank ℂ (Signal M) := by
    by_contra! g
    rw [(hankel M h).singularValues_of_finrank_le g] at ht
    exact lt_irrefl _ ht
  let i : Forecast.Index (Signal M) := ⟨n,hn⟩
  let v := Forecast.basisR A i
  refine ⟨v,?_,?_⟩
  · intro e
    have b := put_norm v behind_inj
    rw [e,norm_zero] at b
    exact (Forecast.basisR A).orthonormal.ne_zero i (norm_eq_zero.mp b.symm)
  unfold Eigen
  rw [padded_vec pad,padded_adj pad,← map_smul]
  have r := A.isPositive_adjoint_comp_self.isSymmetric.apply_eigenvectorBasis rfl i
  rw [← Forecast.sigma_sq,Forecast.sigma_eq_mathlib] at r
  exact congrArg (put behind) r

theorem exists_short (pad : ∀ d, M < d → h d = 0) (ht : 0 < (hankel M h).singularValues n) :
    ∃ d ≤ M, ∃ v : Signal M,
      Short (kernel M h) ((hankel M h).singularValues n) d (put behind v) := by
  let W := fun d : ℕ => ∃ x : Lattice, Through x 0 ∧ From x (1-d) ∧ x ≠ 0 ∧
    Eigen (kernel M h) ((hankel M h).singularValues n) x
  have top : W M := by
    obtain ⟨x,a,b⟩ := exists_eigen pad ht
    refine ⟨put behind x,put_behind _,?_,a,b⟩
    intro j e
    exact put_off _ _ fun i => by unfold behind; omega
  have ex : ∃ d, W d := ⟨M,top⟩
  let d := Nat.find ex
  have dm : d ≤ M := Nat.find_min' ex top
  obtain ⟨x,hx,s,a,b⟩ := (show W d from Nat.find_spec ex)
  have p : 0 < d := by
    by_contra! hd
    apply a
    apply lp.ext
    funext i
    rcases lt_or_ge 0 i with t|t
    · exact hx i t
    · exact s i (by omega)
  refine ⟨d,dm,get behind x,?_⟩
  rw [past_recover hx (s.tighter (by omega))]
  refine ⟨a,s,b,?_⟩
  intro y l r e
  by_contra z
  have w : W (d-1) := ⟨y,l,r.tighter (by omega),z,e⟩
  exact (not_le_of_gt (show d-1 < d by omega)) (Nat.find_min' ex w)

end Causal
end Chirp
#print axioms Chirp.Causal.padded_vec
#print axioms Chirp.Causal.padded_adj
#print axioms Chirp.Causal.exists_short
