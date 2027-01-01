import CausalAccuracy

open Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Causal
open Expansion Paths Counts
open Dilation
variable {M N n H : ℕ} {ρ τ : ℝ} {h : ℕ → ℂ}
variable {m : ℕ}

/-- Feed a vector to the processor in reversed cut order. -/
def history (v : Signal M) (i : ℕ) := if h : i < M then v (Fin.rev ⟨i,h⟩) else 0

lemma history_at (v : Signal M) (j : Fin M) : history v (Fin.rev j) = v j := by
  rw [history,dif_pos (Fin.rev j).isLt]
  exact congrArg (fun i => v i) (Fin.rev_rev j)

lemma history_energy (v : Signal M) :
    ∑ i ∈ Finset.range M, ‖history v i‖^2 = ‖v‖^2 := by
  rw [← Fin.sum_univ_eq_sum_range,← Equiv.sum_comp (Fin.revPerm (n := M))
    (fun i : Fin M => ‖history v i‖^2),PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ => by rw [Fin.revPerm_apply,history_at]

theorem history_sample (pad : ∀ d, M < d → h d = 0) (v : Signal M) (i : Fin M) :
    Dilation.sample 1 M M h (history v) (M+i.val) = hankel M h v i := by
  rw [Dilation.sample,Finset.sum_comm,← Fin.sum_univ_eq_sum_range,hankel_apply]
  refine (Equiv.sum_comp (Fin.revPerm (n := M)) _).symm.trans ?_
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fin.revPerm_apply,history_at,one_mul]
  simp only [Fin.val_rev]
  by_cases p : i.val+j.val+1 ≤ M
  · rw [Finset.sum_eq_single (i.val+j.val+1)]
    · rw [if_pos (by omega)]
    · intro l _ hl
      exact if_neg (by omega)
    · rw [Finset.mem_range]; omega
  rw [pad _ (by omega),zero_mul]
  apply Finset.sum_eq_zero
  intro l hl
  rw [Finset.mem_range] at hl
  exact if_neg (by omega)

def encode (step : ℕ → Line m → ℂ → Line m) (s : Line m) (v : Signal M) :=
  run step s (input M (history v)) M

def forecast (M : ℕ) (step : ℕ → Line m → ℂ → Line m) (out : ℕ → Line m → ℂ → ℂ)
    (z : Line m) : Signal M :=
  WithLp.toLp 2 fun i => out (M+i.val) (run (fun j => step (M+j)) z (fun _ => 0) i.val) 0

theorem restart (step : ℕ → Line m → ℂ → Line m) (s : Line m) (v : Signal M) (i : ℕ) :
    run step s (input M (history v)) (M+i) =
      run (fun j => step (M+j)) (encode step s v) (fun _ => 0) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← Nat.add_assoc,run,run,ih,input,if_neg (by omega)]

lemma late_energy (M : ℕ) (f : ℕ → ℝ) (p : ∀ i, 0 ≤ f i) :
    (∑ i : Fin M, f (M+i.val)) ≤ ∑ i ∈ Finset.range (M+M+1), f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (M+i)),Finset.sum_range_succ,
    Finset.sum_range_add]
  exact (le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ => p i))).trans
    (le_add_of_nonneg_right (p _))

end Causal
end Chirp
#print axioms Chirp.Causal.history_energy
#print axioms Chirp.Causal.history_sample
#print axioms Chirp.Causal.restart
