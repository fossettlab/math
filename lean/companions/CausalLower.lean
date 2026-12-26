import CausalEncoder
import FiniteTheorem
import Antipodes

open Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Causal
open Expansion Paths Counts
open Dilation
variable {M N n H : ℕ} {ρ τ : ℝ} {h : ℕ → ℂ}
variable {m : ℕ}
open Forecast

theorem linear_lower (pad : ∀ d, M < d → h d = 0) (ht : 0 ≤ τ) :
    Fintype.card (active (hankel M h) τ) ≤ stat 1 M h τ := by
  let m := stat 1 M h τ
  have u : Fits 1 M m h τ := Nat.find_spec (show ∃ n, Fits 1 M n h τ from
    ⟨_,fits_delay 1 M h τ⟩)
  obtain ⟨T,O,ok⟩ := u
  obtain ⟨J,e⟩ := encode_linear T M
  let f := fun _ : ℕ => fun a b => T (a,b)
  let g := fun _ : ℕ => fun a b => O (a,b)
  have a := linear_cut_lower (hankel M h) τ ht J (forecast M f g) (by
    intro v
    rw [e]
    exact forecast_gain pad ht ok v)
  simpa only [Line,finrank_pi,Fintype.card_fin] using a

/-- The prefix hypothesis suffices for a continuous encoder. The
decoder need not even be measurable. The real sphere theorem is
explicitly supplied here. -/
theorem nonlinear_lower (bu : RealAntipodes) (pad : ∀ d, M < d → h d = 0) (ht : 0 ≤ τ) :
    Fintype.card (active (hankel M h) τ) ≤ general 1 M h τ := by
  let m := general 1 M h τ
  have u : Feasible 1 M m h τ := Nat.find_spec (show ∃ n, Feasible 1 M n h τ from
    ⟨_,inclusion (fits_delay 1 M h τ)⟩)
  obtain ⟨F,s,O,c,ok⟩ := u
  have a := continuous_cut_lower (hankel M h) τ ht (encode F s) (forecast M F O)
    (forecast_gain pad ht ok) (encode_continuous c M) (fun h => complex_antipodes bu h)
  simpa only [Line,finrank_pi,Fintype.card_fin] using a

theorem accurate_mono {a b : ℝ} (ha : 0 ≤ a) (e : a ≤ b)
    {F : ℕ → Line m → ℂ → Line m} {O : ℕ → Line m → ℂ → ℂ} {s : Line m}
    (ok : Accurate 1 M h a F s O) : Accurate 1 M h b F s O := by
  intro N R x hr r
  exact (ok N R x hr r).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ha e _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

theorem stat_anti (M : ℕ) (h : ℕ → ℂ) : AntitoneOn (stat 1 M h) (Ioi 0) := by
  intro a ha b _ e
  have u : Fits 1 M (stat 1 M h a) h a := Nat.find_spec (show ∃ n, Fits 1 M n h a from
    ⟨_,fits_delay 1 M h a⟩)
  obtain ⟨T,O,ok⟩ := u
  exact Nat.find_min' _ (show Fits 1 M (stat 1 M h a) h b from
    ⟨T,O,accurate_mono (le_of_lt ha) e ok⟩)

end Causal
end Chirp
#print axioms Chirp.Causal.linear_lower
#print axioms Chirp.Causal.nonlinear_lower
#print axioms Chirp.Causal.stat_anti
