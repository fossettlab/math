import Delay
import Orbit

namespace Dilation
open Module
noncomputable section
open scoped Classical

def Feasible (d L m : ℕ) (h : ℕ → ℂ) (τ : ℝ) :=
  ∃ (step : ℕ → Line m → ℂ → Line m) (s : Line m) (out : ℕ → Line m → ℂ → ℂ),
    Prefix step s ∧ Accurate d L h τ step s out

theorem inclusion {d L m : ℕ} {h : ℕ → ℂ} {τ : ℝ} :
    Fits d L m h τ → Feasible d L m h τ := by
  rintro ⟨T,O,ok⟩
  refine ⟨_,0,_,?_,ok⟩
  intro k
  have hc (i : ℕ) : Continuous (fun x : Fin k → ℂ =>
      run (fun _ s z => T (s,z)) 0 (fun j => if hj : j < k then x ⟨j,hj⟩ else 0) i) := by
    induction i with
    | zero => exact continuous_const
    | succ i ih =>
      simp only [run]
      exact T.continuous_of_finiteDimensional.comp (ih.prodMk
        (show Continuous (fun x : Fin k → ℂ => if hi : i < k then x ⟨i,hi⟩ else 0) by
          by_cases hi : i < k
          · simp only [dif_pos hi]; exact continuous_apply _
          · simp only [dif_neg hi]; exact continuous_const))
  exact hc k

def stat (d L : ℕ) (h : ℕ → ℂ) (τ : ℝ) :=
  Nat.find (show ∃ m, Fits d L m h τ from ⟨_,fits_delay d L h τ⟩)

def general (d L : ℕ) (h : ℕ → ℂ) (τ : ℝ) :=
  Nat.find (show ∃ m, Feasible d L m h τ from ⟨_,inclusion (fits_delay d L h τ)⟩)

theorem upper (d L : ℕ) (h : ℕ → ℂ) (τ : ℝ) :
    general d L h τ ≤ stat d L h τ ∧ stat d L h τ ≤ d*L := by
  have a : Fits d L (stat d L h τ) h τ := Nat.find_spec (show ∃ m, Fits d L m h τ from ⟨_,fits_delay d L h τ⟩)
  exact ⟨Nat.find_min' _ (inclusion a),Nat.find_min' _ (fits_delay d L h τ)⟩

theorem stationary_minima (h : ℕ → ℂ) (L : ℕ) (R τ : ℝ) (ht : 0 ≤ τ)
    (lo : RadiusLower h L R) (hi : ∃ c : ℂ, ∀ w : ℂ, ‖w‖ = 1 → ‖curve h L w - c‖ ≤ R)
    (d : ℕ) [NeZero d] :
    (R ≤ τ → stat d L h τ = 0) ∧ (τ < R → d ≤ stat d L h τ) := by
  obtain ⟨a,_,b⟩ := stationary_bounds d L h R τ ht lo hi
  exact ⟨fun le => Nat.eq_zero_of_le_zero (Nat.find_min' _ (a le)),
    fun lt => b lt _ (Nat.find_spec (show ∃ m, Fits d L m h τ from ⟨_,fits_delay d L h τ⟩))⟩

/-- The paper's theorem, in natural coordinates with γ = 1/K.
The external sphere theorem is required only for the nonlinear growth bound. -/
theorem dilation (sphere : SphereTheorem) (h : ℕ → ℂ) (L : ℕ) :
    ∃ R : ℝ, RadiusLower h L R ∧
    (∃ c : ℂ, ∀ w : ℂ, ‖w‖ = 1 → ‖curve h L w - c‖ ≤ R) ∧
    ∀ τ : ℝ, 0 ≤ τ →
    (R ≤ τ → ∀ d : ℕ, 0 < d → stat d L h τ = 0 ∧ general d L h τ = 0) ∧
    (τ < R → ∃ K : ℕ, 0 < K ∧ ∀ d : ℕ, 0 < d →
      d ≤ K * general d L h τ ∧ general d L h τ ≤ stat d L h τ ∧
      stat d L h τ ≤ d*L ∧ d ≤ stat d L h τ) := by
  obtain ⟨R,lo,hi⟩ := enclosing h L
  refine ⟨R,lo,hi,fun τ ht => ⟨?_,?_⟩⟩
  · intro le d hd
    haveI : NeZero d := ⟨hd.ne'⟩
    have st := (stationary_minima h L R τ ht lo hi d).1 le
    exact ⟨st,Nat.eq_zero_of_le_zero ((upper d L h τ).1.trans st.le)⟩
  intro lt
  obtain ⟨K,pos,bound⟩ := sample_growth h L R τ ht lt lo
  refine ⟨K,pos,fun d hd => ?_⟩
  haveI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨step,s,out,hc,ok⟩ : Feasible d L (general d L h τ) h τ := Nat.find_spec (show ∃ m, Feasible d L m h τ from ⟨_,inclusion (fits_delay d L h τ)⟩)
  have low := bound d _ (from_spheres sphere _ _) step s out hc ok
  obtain ⟨u,v⟩ := upper d L h τ
  refine ⟨?_,u,v,(stationary_minima h L R τ ht lo hi d).2 lt⟩
  simpa [Line] using low

#print axioms upper
#print axioms stationary_minima
#print axioms dilation
end
end Dilation
