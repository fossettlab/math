import CausalHistory

open Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Causal
open Expansion Paths Counts
open Dilation
variable {M N n H : ℕ} {ρ τ : ℝ} {h : ℕ → ℂ}
variable {m : ℕ}
variable {F : ℕ → Line m → ℂ → Line m} {s : Line m} {O : ℕ → Line m → ℂ → ℂ}

/-- Every sample-level processor gives an encoder and an unconstrained
decoder for the original Hankel matrix. Only the next M outputs enter. -/
theorem forecast_gain (pad : ∀ d, M < d → h d = 0) (ht : 0 ≤ τ)
    (ok : Accurate 1 M h τ F s O) (v : Signal M) :
    ‖hankel M h v - forecast M F O (encode F s v)‖ ≤ τ * ‖v‖ := by
  let y := input M (history v)
  let a := fun t => ‖Dilation.sample 1 M M h (history v) t - O t (run F s y t) (y t)‖^2
  have e := ok M (M+M+1) (history v) (by omega) (by omega)
  rw [history_energy] at e
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,PiLp.norm_sq_eq_of_L2]
  apply le_trans _ ((late_energy M a (fun _ => sq_nonneg _)).trans e)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  change ‖hankel M h v i - O (M+i.val) (run (fun j => F (M+j)) (encode F s v)
    (fun _ => 0) i.val) 0‖^2 = a (M+i.val)
  unfold a y
  rw [history_sample pad,restart]
  rw [input,if_neg (by omega)]

def reverseLine (M : ℕ) : Signal M →ₗ[ℂ] Line M where
  toFun v i := v i.rev
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem encode_continuous (e : Prefix F s) (M : ℕ) :
    Continuous (fun v : Signal M => encode F s v) := by
  have a (v : Signal M) : input M (history v) =
      fun i => if h : i < M then reverseLine M v ⟨i,h⟩ else 0 := by
    funext i
    by_cases h : i < M <;> simp [input,history,h,reverseLine]
  simp only [encode,a]
  exact (e M).comp (reverseLine M).continuous_of_finiteDimensional

/-- The encoder of a stationary linear machine is a linear map. -/
theorem encode_linear (T : Update m) (M : ℕ) :
    ∃ A : Signal M →ₗ[ℂ] Line m, ∀ v : Signal M,
      A v = encode (fun _ s x => T (s,x)) 0 v := by
  suffices a : ∀ i ≤ M, ∃ A : Signal M →ₗ[ℂ] Line m, ∀ v : Signal M,
      A v = run (fun _ s x => T (s,x)) 0 (input M (history v)) i from a M le_rfl
  intro i hi
  induction i with
  | zero => exact ⟨0,fun _ => rfl⟩
  | succ i ih =>
    obtain ⟨A,e⟩ := ih (by omega)
    have l : i < M := by omega
    let p := (LinearMap.proj (R := ℂ) (φ := fun _ : Fin M => ℂ) ⟨i,l⟩).comp (reverseLine M)
    refine ⟨T.comp (A.prod p),?_⟩
    intro v
    change T (A v,p v) = _
    rw [run,input,if_pos l,history,dif_pos l,e]
    rfl

end Causal
end Chirp
#print axioms Chirp.Causal.forecast_gain
#print axioms Chirp.Causal.encode_continuous
#print axioms Chirp.Causal.encode_linear
