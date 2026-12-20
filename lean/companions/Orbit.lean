import Stream

namespace Dilation
noncomputable section
open Module Finset

/-- Linear sphere form of the prime cyclic Borsuk–Ulam theorem.
The domain action is by the p-th roots themselves. This is a hypothesis. -/
def SphereTheorem : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime →
  ∀ (X Y : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y],
    finrank ℂ Y < finrank ℂ X →
    ∀ T : rootsOfUnity p ℂ → Y →ₗ[ℂ] Y,
    (∀ y, T 1 y = y) →
    (∀ a b y, T (a*b) y = T a (T b y)) →
    (∀ a y, ‖T a y‖ = ‖y‖) →
    (∀ a, a ≠ 1 → ∀ y, T a y = y → y = 0) →
    ∀ F : X → Y, Continuous F →
    (∀ a x, F (grid p a • x) = T a (F x)) →
    ∃ x, ‖x‖ = 1 ∧ F x = 0

variable {p : ℕ} [NeZero p] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
abbrev Ph (p : ℕ) := rootsOfUnity p ℂ

def total (p : ℕ) [NeZero p] (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    (Ph p → V) →ₗ[ℂ] V where
  toFun u := ∑ a, u a
  map_add' _ _ := by simp [sum_add_distrib]
  map_smul' _ _ := by simp [smul_sum]

abbrev Centered (p : ℕ) [NeZero p] (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] :=
  ↥(LinearMap.ker (total p V))

theorem dim_centered [FiniteDimensional ℂ V] :
    finrank ℂ (Centered p V) = (p-1) * finrank ℂ V := by
  have sur : Function.Surjective (total p V) := by
    intro v
    classical
    exact ⟨fun a => if a = 1 then v else 0, by simp [total]⟩
  have eq := (total p V).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur, finrank_top, finrank_pi_fintype] at eq
  simp [Ph,Complex.card_rootsOfUnity] at eq
  unfold Centered
  rw [Nat.sub_mul, one_mul]
  rw [add_comm] at eq
  exact (Nat.sub_eq_of_eq_add eq.symm).symm

def rotate (a : Ph p) : Centered p V →ₗ[ℂ] Centered p V where
  toFun y := ⟨fun b => y.val (b*a), by
    change ∑ b, y.val (b*a) = 0
    exact (Equiv.sum_comp (Equiv.mulRight a) y.val).trans y.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rotate_mul (a b : Ph p) (y : Centered p V) :
    rotate (a*b) y = rotate a (rotate b y) := by
  ext i
  change y.val (i*(a*b)) = y.val (i*a*b)
  rw [mul_assoc]

theorem rotate_norm (a : Ph p) (y : Centered p V) : ‖rotate a y‖ = ‖y‖ := by
  have h (b : Ph p) (u : Centered p V) : ‖rotate b u‖ ≤ ‖u‖ :=
    (pi_norm_le_iff_of_nonneg (x := (rotate b u).val) (norm_nonneg u)).mpr
      fun i => norm_le_pi_norm u.val (i*b)
  apply le_antisymm (h a y)
  have eq : rotate a⁻¹ (rotate a y) = y := by
    rw [← rotate_mul, inv_mul_cancel]
    ext i
    exact congrArg y.val (mul_one i)
  simpa only [eq] using h a⁻¹ (rotate a y)

theorem rotate_free (hp : p.Prime) (a : Ph p) (ha : a ≠ 1)
    (y : Centered p V) (eq : rotate a y = y) : y = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have step (i : Ph p) : y.val (i*a) = y.val i := congrFun (congrArg Subtype.val eq) i
  have const (i : Ph p) : y.val i = y.val 1 := by
    have card : Nat.card (Ph p) = p := by rw [Nat.card_eq_fintype_card, Complex.card_rootsOfUnity]
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp (mem_zpowers_of_prime_card (g' := i) card ha)
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add, zpow_one, step, ih]
    | pred n ih =>
      have hh := step (a ^ (-(n:ℤ) - 1))
      rw [← zpow_add_one, sub_add_cancel] at hh
      exact hh.symm.trans ih
  have z : ∑ i : Ph p, y.val i = 0 := y.property
  rw [sum_congr rfl (fun i _ => const i), sum_const, card_univ, Complex.card_rootsOfUnity,
    ← Nat.cast_smul_eq_nsmul ℂ] at z
  have h0 := (smul_eq_zero.mp z).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne p))
  ext i
  exact (const i).trans h0

def centerOrbit (u : Ph p → V) : Centered p V :=
  ⟨fun a => (p:ℂ) • u a - ∑ b, u b, by
    change ∑ a : Ph p, ((p:ℂ) • u a - ∑ b, u b) = 0
    rw [sum_sub_distrib, ← smul_sum, sum_const, card_univ, Complex.card_rootsOfUnity,
      Nat.cast_smul_eq_nsmul, sub_self]⟩

theorem orbitPoint (sphere : SphereTheorem)
    (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    [FiniteDimensional ℂ V] (hp : p.Prime)
    (lt : (p-1)*finrank ℂ V < finrank ℂ X) (E : X → V) (cont : Continuous E) :
    ∃ x : X, ‖x‖ = 1 ∧ ∀ a : Ph p, E (grid p a • x) = E (grid p 1 • x) := by
  let F := fun x : X => centerOrbit (fun a : Ph p => E (grid p a • x))
  have dim : finrank ℂ (Centered p V) < finrank ℂ X := by
    rw [dim_centered]
    exact lt
  have cf : Continuous F := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro a
    apply Continuous.sub
    · exact continuous_const.smul (cont.comp (continuous_const.smul continuous_id))
    · exact continuous_finsetSum _ fun b _ => cont.comp (continuous_const.smul continuous_id)
  have equiv (a : Ph p) (x : X) : F (grid p a • x) = rotate a (F x) := by
    apply Subtype.ext
    funext b
    change (p:ℂ) • E (grid p b • grid p a • x) - ∑ i : Ph p, E (grid p i • grid p a • x) =
      (p:ℂ) • E (grid p (b*a) • x) - ∑ i : Ph p, E (grid p i • x)
    simp only [smul_smul, ← map_mul]
    exact congrArg (fun v => (p:ℂ) • E (grid p (b*a) • x) - v)
      (Equiv.sum_comp (Equiv.mulRight a) (fun i => E (grid p i • x)))
  have iden (y : Centered p V) : rotate 1 y = y := by
    apply Subtype.ext
    funext i
    exact congrArg y.val (mul_one i)
  obtain ⟨x,hx,zero⟩ := sphere p hp X (Centered p V) dim rotate iden rotate_mul
    rotate_norm (rotate_free hp) F cf equiv
  refine ⟨x,hx,fun a => ?_⟩
  have same (b : Ph p) : (p:ℂ) • E (grid p b • x) - ∑ i : Ph p, E (grid p i • x) = 0 :=
    congrFun (congrArg Subtype.val zero) b
  exact smul_right_injective _ (Nat.cast_ne_zero.mpr hp.ne_zero : (p:ℂ) ≠ 0)
    ((sub_eq_zero.mp (same a)).trans (sub_eq_zero.mp (same 1)).symm)

theorem from_spheres (sphere : SphereTheorem)
    (X S : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S] : Cyclic X S := by
  intro p n hp lt E cont
  haveI : NeZero p := ⟨hp.ne_zero⟩
  apply orbitPoint sphere X hp _ E cont
  simpa [finrank_pi_fintype, mul_left_comm, mul_assoc, mul_comm] using lt

#print axioms from_spheres
end
end Dilation
