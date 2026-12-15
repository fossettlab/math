import CutBounds

namespace Forecast
open Module Finset
noncomputable section
variable {X Y Z : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [FiniteDimensional ℂ X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  [FiniteDimensional ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- A linear state at a cut must have at least as many complex coordinates
as there are singular values strictly above the error tolerance. -/
theorem linear_cut_lower [FiniteDimensional ℂ Z] (J : X →ₗ[ℂ] Y) (τ : ℝ) (ht : 0 ≤ τ)
    (E : X →ₗ[ℂ] Z) (D : Z → Y) (ok : ∀ x, ‖J x - D (E x)‖ ≤ τ * ‖x‖) :
    Fintype.card (active J τ) ≤ finrank ℂ Z := by
  rw [← count_strong]
  apply linear_memory_lower (J.comp (strong J τ).subtype) (E.comp (strong J τ).subtype) D τ
  · intro x hx
    exact strong_gain J τ ht x x.property (fun eq => hx (Subtype.ext eq))
  exact fun x => ok x

/-- The topological statement is an explicit hypothesis on the high-gain sphere. -/
theorem continuous_cut_lower (J : X →ₗ[ℂ] Y) (τ : ℝ) (ht : 0 ≤ τ)
    (E : X → Z) (D : Z → Y) (ok : ∀ x, ‖J x - D (E x)‖ ≤ τ * ‖x‖)
    (cont : Continuous E)
    (bu : finrank ℂ Z < finrank ℂ (strong J τ) → ∀ f : strong J τ → Z, Continuous f →
      ∃ x, ‖x‖ = 1 ∧ f x = f (-x)) :
    Fintype.card (active J τ) ≤ finrank ℂ Z := by
  rw [← count_strong]
  refine continuous_memory_lower (J.comp (strong J τ).subtype) (fun x => E x) D τ
    ?_ ?_ (cont.comp continuous_subtype_val) bu
  · intro x hx
    have h : ‖(x : X)‖ = 1 := hx
    have g := strong_gain J τ ht x x.property (norm_ne_zero_iff.mp (by rw [h]; norm_num))
    rw [h, mul_one] at g
    exact g
  · intro x hx
    have h : ‖(x : X)‖ = 1 := hx
    have bound := ok (x : X)
    rw [h, mul_one] at bound
    exact bound

/-- For a consistent sequence of cut maps, the state is the projected forecast
in coordinates. History and input are the window vector and squared pulse norm.
The horizon is arbitrary, including any required output flush. -/
theorem finite_upper (J : ℕ → X →ₗ[ℂ] Y) (S : Y →ₗ[ℂ] Y)
    (hist : ℕ → X) (y b : ℕ → Y) (cost : Y → ℝ) (input : ℕ → ℝ)
    (M N : ℕ) (hM : 0 < M) (τ : ℝ)
    (init : y 0 = 0) (pin : ∀ t, 0 ≤ input t)
    (shift : ∀ v, ‖S v‖^2 + cost v = ‖v‖^2)
    (step : ∀ t, y (t+1) = S (y t) + b t)
    (cut : ∀ t, y (t+1) = J (t+1) (hist t))
    (window : ∀ t, ‖hist t‖^2 = ∑ j ∈ range M, if j ≤ t then input (t-j) else 0) :
    let a := τ / Real.sqrt M
    let P := fun t => kept (J t) a
    (∀ t, finrank ℂ (P t) ≤ Fintype.card (active (J t) a)) ∧
    (∑ t ∈ range N, cost (decode (P t) (run P S b t) - y t) ≤
      τ^2 * ∑ t ∈ range N, input t) := by
  intro a P
  refine ⟨fun t => kept_size (J t) a,
    coordinate_error P S y b cost input M N a τ init pin shift step ?_ ?_⟩
  · intro t
    rw [cut t, ← window t]
    exact kept_tail (J (t+1)) a (hist t)
  · have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    unfold a
    rw [div_pow, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hm]

#print axioms linear_cut_lower
#print axioms continuous_cut_lower
#print axioms finite_upper
end
end Forecast
