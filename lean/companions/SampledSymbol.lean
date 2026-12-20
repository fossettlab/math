import Aliases
import SymbolRate
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Expansion

open Asymptotics Term
variable (a : ℝ → ℂ) (f : ℝ → ℝ) {H v : ℝ}

def sample (H v : ℝ) (n : ℕ) :=
  a (n/H) * oscillation (2*Real.pi*(H*f (n/H)-n*v))

def difference (H v x : ℝ) :=
  let u := max x 0
  a u * oscillation (2*Real.pi*(H*f u-H*u*v)) -
    a 0 * (Real.exp (-u) * oscillation (-2*Real.pi*H*u*v))

lemma left_zero (hf : f 0 = 0) (x : ℝ) (hx : x ≤ 0) : difference a f H v x = 0 := by
  simp [difference,max_eq_right hx,hf,oscillation]

theorem sampled_difference (hf : f 0 = 0) (hh : 0 < H) (s : Summable (sample a f H v)) :
    (∑' n : ℤ, difference a f H v (n/H)) =
      (∑' n : ℕ, sample a f H v n) - refTerm (a 0) (Real.exp (-1/H)) v := by
  let F := fun n : ℤ => difference a f H v (n/H)
  have sub : Function.support F ⊆ Set.range (fun n : ℕ => (n : ℤ)) := by
    intro z hz
    by_cases h : 0 ≤ z
    · exact ⟨z.toNat,Int.toNat_of_nonneg h⟩
    exact (hz (left_zero a f hf _ (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast
      (not_le.mp h).le) hh.le))).elim
  have eq := (show Function.Injective (fun n : ℕ => (n:ℤ)) from Int.ofNat_injective).tsum_eq sub
  rw [← eq]
  apply HasSum.tsum_eq
  apply (s.hasSum.sub (reference_sum (a 0) v hh)).congr_fun
  intro n
  simp only [F,difference,Int.cast_natCast,max_eq_left (by positivity : 0 ≤ (n:ℝ)/H),
    sample,mul_div_cancel₀ _ hh.ne',mul_pow,tone,oscillation,← Complex.exp_nat_mul]
  rw [show -((n:ℝ)/H) = n*(-1/H) by ring,Real.exp_nat_mul,Complex.ofReal_pow]
  congr 4
  push_cast
  have nz : (H:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  field_simp

theorem sampled_expansion (ha : Continuous a) (hf : Continuous f) (h0 : f 0 = 0)
    (hh : 0 < H) (s : Summable (sample a f H v)) {N : ℕ} (hn : 0 < N)
    {δ M : ℝ} (hd : 0 < δ) (hm : 0 ≤ M) (gap : ∀ z : ℤ, δ*weight z ≤ |v+z|)
    (A R : Side H v N)
    (ca : ∀ w, A.a.val A.p 0 w = a 0) (cr : ∀ w, R.a.val R.p 0 w = a 0)
    (mass : ∀ z, (∫ x in Ioi (0:ℝ), ‖A.B z (N+1) x‖) +
      (∫ x in Ioi (0:ℝ), ‖R.B z (N+1) x‖) ≤ M/weight z^(N+1))
    (decay : IsBigO (cocompact ℝ) (mesh H (difference a f H v)) (fun x : ℝ => |x|^(-(2:ℝ))))
    (interior : ℂ)
    (split : ∀ z, aliasIntegral H (difference a f H v) z =
      (if z = 0 then interior else 0) + (A.main z - R.main z)) :
    ‖(∑' n : ℕ, sample a f H v n) / (Real.sqrt H:ℂ) -
      ((Real.sqrt H:ℂ)*interior + endpointSymbol A.smooth R.smooth A.a R.a (a 0) H N v)‖
      ≤ 4*M*Real.sqrt H/H^(N+1) := by
  have e := expansion hh hn hd hm gap A R ((ca 0).trans (cr 0).symm)
    (fun w => (ca w).trans (ca 0).symm) (fun w => (cr w).trans (cr 0).symm)
    mass _ (left_zero a f h0) (by unfold difference oscillation; fun_prop) decay interior split
  rw [sampled_difference a f h0 hh s] at e
  unfold endpointSymbol
  convert e using 2
  ring

end Expansion
end Chirp
#print axioms Chirp.Expansion.sampled_difference
#print axioms Chirp.Expansion.sampled_expansion
