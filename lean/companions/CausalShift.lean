import Transport
import Localization

open Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Causal
open ContinuousLinearMap
open scoped ComplexConjugate
local notation "δ₀" => impulse 0

abbrev Op := Lattice →L[ℂ] Lattice

def shiftLin (k : ℤ) : Lattice →ₗ[ℂ] Lattice where
  toFun x := ⟨fun i => x (i-k), by
    apply memℓp_gen
    simpa [Function.comp_def] using (energy x).summable.comp_injective
      (show Function.Injective (fun i : ℤ => i-k) from fun _ _ h => sub_left_inj.mp h)⟩
  map_add' _ _ := by apply lp.ext; rfl
  map_smul' _ _ := by apply lp.ext; rfl

lemma shiftLin_norm (k : ℤ) (x : Lattice) : ‖shiftLin k x‖ = ‖x‖ := by
  have t := (Equiv.subRight k).tsum_eq (fun i => ‖x i‖^2)
  change ∑' i, ‖shiftLin k x i‖^2 = _ at t
  rw [(energy _).tsum_eq,(energy _).tsum_eq] at t
  nlinarith [norm_nonneg (shiftLin k x),norm_nonneg x]

def S (k : ℤ) : Op := (shiftLin k).mkContinuous 1 fun x => by
  rw [shiftLin_norm,one_mul]

lemma shift_at (k : ℤ) (x : Lattice) (i : ℤ) : S k x i = x (i-k) := rfl

lemma shift_norm (k : ℤ) (x : Lattice) : ‖S k x‖ = ‖x‖ := shiftLin_norm _ _

lemma shift_add (j k : ℤ) (x : Lattice) : S j (S k x) = S (j+k) x := by
  apply lp.ext
  funext i
  simp only [shift_at,sub_add_eq_sub_sub]

lemma shift_zero (x : Lattice) : S 0 x = x := by
  apply lp.ext
  funext i
  rw [shift_at,sub_zero]

lemma shift_adjoint (k : ℤ) : adjoint (S k) = S (-k) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [adjoint_inner_left,lp.inner_eq_tsum,lp.inner_eq_tsum]
  rw [← (Equiv.addRight k).tsum_eq (fun i => ⟪x i,S k y i⟫_ℂ)]
  simp [shift_at]

lemma impulse_at (i j : ℤ) : impulse i j = if j = i then 1 else 0 := by
  simp [impulse,lp.single_apply,Pi.single_apply]

lemma inner_delta (i : ℤ) (x : Lattice) : ⟪impulse i,x⟫_ℂ = x i := by
  simp [impulse,lp.inner_single_left]

lemma delta_inner (i : ℤ) (x : Lattice) : ⟪x,impulse i⟫_ℂ = conj (x i) := by
  rw [← inner_delta i x,inner_conj_symm]

lemma shift_delta (k : ℤ) : S k δ₀ = impulse k := by
  apply lp.ext
  funext i
  simp [shift_at,impulse_at,sub_eq_zero]

/-- Translation invariance on the two-sided time lattice. -/
def Laurent (T : Op) : Prop := ∀ k x, T (S k x) = S k (T x)

variable {A B : Op}

lemma Laurent.comp (a : Laurent A) (b : Laurent B) : Laurent (A.comp B) :=
  fun k x => by rw [comp_apply,comp_apply,b,a]

lemma Laurent.sub (a : Laurent A) (b : Laurent B) : Laurent (A-B) :=
  fun k x => by rw [sub_apply,sub_apply,map_sub,a,b]

lemma Laurent.smul (a : Laurent A) (c : ℂ) : Laurent (c • A) :=
  fun k x => by rw [smul_apply,smul_apply,map_smul,a]

lemma Laurent.adj (a : Laurent A) : Laurent (adjoint A) := by
  intro k x
  have t : A.comp (S (-k)) = (S (-k)).comp A := by
    apply ContinuousLinearMap.ext
    exact a _
  have e := congrArg (fun T : Op => adjoint T) t
  simp only [adjoint_comp,shift_adjoint,neg_neg] at e
  exact DFunLike.congr_fun e.symm x

theorem Laurent.entry (a : Laurent A) (i j : ℤ) :
    A (impulse j) i = A δ₀ (i-j) := by
  rw [← shift_delta j,a,shift_at]

theorem Laurent.reflect (a : Laurent A) (i j : ℤ) :
    adjoint A (impulse i) j = conj (A δ₀ (i-j)) := by
  rw [← inner_delta,adjoint_inner_right,delta_inner,a.entry]

end Causal
end Chirp
#print axioms Chirp.Causal.shift_norm
#print axioms Chirp.Causal.shift_adjoint
#print axioms Chirp.Causal.Laurent.adj
#print axioms Chirp.Causal.Laurent.entry
#print axioms Chirp.Causal.Laurent.reflect
