import Paired
import Reference
import Mathlib.Analysis.Fourier.PoissonSummation
open scoped FourierTransform
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Expansion

open Asymptotics Term

def mesh (H : ℝ) (F : ℝ → ℂ) (x : ℝ) := F (x/H)
def aliasIntegral (H : ℝ) (F : ℝ → ℂ) (z : ℤ) :=
  ∫ u in Ioi (0:ℝ), oscillation (-2*Real.pi*H*u*z) * F u

theorem scaled_transform {H : ℝ} (hh : 0 < H) (F : ℝ → ℂ) (left : ∀ x ≤ 0, F x = 0)
    (z : ℤ) : 𝓕 (mesh H F) (z:ℝ) = H * aliasIntegral H F z := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  let g := fun x : ℝ => Complex.exp (↑(-2*Real.pi*x*z)*Complex.I) • mesh H F x
  have e : (Ioi (0:ℝ)).indicator g = g := by
    funext x
    by_cases hx : x ∈ Ioi (0:ℝ)
    · exact indicator_of_mem hx _
    rw [indicator_of_notMem hx]
    simp [g,mesh,left _ (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hx) hh.le)]
  have sc := integral_comp_mul_left_Ioi g 0 hh
  have eg : (∫ x in Ioi (0:ℝ), g x) = ∫ x, g x := by
    rw [← integral_indicator measurableSet_Ioi,e]
  rw [mul_zero,eg,Complex.real_smul,
    Complex.ofReal_inv] at sc
  have eq : aliasIntegral H F z = (H:ℂ)⁻¹ * ∫ x, g x := by
    rw [← sc]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    simp only [g,mesh,smul_eq_mul,oscillation,mul_div_cancel_left₀ _ hh.ne']
    congr 2
    push_cast
    ring
  rw [eq,← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast hh.ne'),one_mul]

theorem poisson {H : ℝ} (hh : 0 < H) (F : ℝ → ℂ) (left : ∀ x ≤ 0, F x = 0)
    (cont : Continuous F)
    (decay : IsBigO (cocompact ℝ) (mesh H F) (fun x : ℝ => |x|^(-(2:ℝ))))
    (s : Summable (aliasIntegral H F)) :
    (∑' n : ℤ, F (n/H)) / (Real.sqrt H:ℂ) =
      (Real.sqrt H:ℂ) * ∑' z, aliasIntegral H F z := by
  have id : (fun n : ℤ => 𝓕 (mesh H F) n) =
      fun n => (H:ℂ) * aliasIntegral H F n := funext (scaled_transform hh F left)
  have c : Continuous (mesh H F) := by unfold mesh; fun_prop
  have h := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable c (by norm_num : (1:ℝ)<2)
    decay (by rw [id]; exact s.mul_left _) 0
  simp only [zero_add,scaled_transform hh F left,AddCircle.coe_zero,fourier_eval_zero,
    mul_one,tsum_mul_left] at h
  change (∑' n : ℤ, mesh H F n) / _ = _
  rw [h,div_eq_iff (by exact_mod_cast (Real.sqrt_pos.mpr hh).ne')]
  have he : (Real.sqrt H:ℂ)^2 = H := by exact_mod_cast Real.sq_sqrt hh.le
  linear_combination -(∑' z, aliasIntegral H F z)*he

open scoped ContDiff
/-- One nonstationary side of the paired integral. Only the uncut germs
at zero enter the boundary formula. -/
structure Side (H v : ℝ) (N : ℕ) where
  p : ℝ → ℝ
  smooth : ContDiff ℝ ∞ p
  origin : p 0 = 0
  a : Term
  φ : ℤ → ℝ → ℝ
  B : ℤ → ℕ → ℝ → ℂ
  Q : ℤ → ℕ → ℝ → ℂ
  chain : ∀ z, Chain H (φ z) (B z) (Q z) (N+1)
  germ : ∀ z, ∀ t ≤ N, Q z t 0 = (boundary smooth a t).val p 0 (v+z)

variable {H v : ℝ} {N : ℕ}

def Side.main (A : Side H v N) (z : ℤ) := half (A.φ z) (A.B z 0)
def Side.coeffSum (A : Side H v N) :=
  ∑ t ∈ Finset.range N, total A.p (boundary A.smooth A.a (t+1)) v / (H:ℂ)^(t+2)

theorem Side.sum (A : Side H v N) {δ : ℝ} (hd : 0 < δ)
    (gap : ∀ z : ℤ, δ*weight z ≤ |v+z|) :
    HasSum (fun z => ∑ t ∈ Finset.range N, A.Q z (t+1) 0 / (H:ℂ)^(t+2)) A.coeffSum := by
  unfold coeffSum
  apply hasSum_sum (f := fun t z => A.Q z (t+1) 0 / (H:ℂ)^(t+2))
  intro t ht
  apply HasSum.div_const
  let f := boundary A.smooth A.a (t+1)
  have h : Summable (fun z : ℤ => ‖f.val A.p 0 (v+z)‖) := by
    obtain ⟨C,hc,b⟩ := alias_decay A.smooth A.a hd (t+1) 0
    exact (lattice_bound (H := 1) le_rfl hc (Nat.succ_pos t) _ (fun _ => norm_nonneg _)
      (fun z => b v z (by simpa only [A.origin,zero_sub,abs_neg] using gap z))).1
  have e : total A.p f v = ∑' z : ℤ, f.val A.p 0 (v+z) := by
    simpa [Measure.real,total] using integral_countable (integrable_count_iff.mpr h)
  rw [show total A.p (boundary A.smooth A.a (t+1)) v = _ from e]
  exact h.of_norm.hasSum.congr_fun fun z => A.germ z _ (Finset.mem_range.mp ht)

theorem expansion (hh : 0 < H) (hn : 0 < N) {δ M : ℝ} (hd : 0 < δ) (hm : 0 ≤ M)
    (gap : ∀ z : ℤ, δ*weight z ≤ |v+z|) (A R : Side H v N)
    (match0 : A.a.val A.p 0 0 = R.a.val R.p 0 0)
    (constantA : ∀ w, A.a.val A.p 0 w = A.a.val A.p 0 0)
    (constantR : ∀ w, R.a.val R.p 0 w = R.a.val R.p 0 0)
    (mass : ∀ z, (∫ x in Ioi (0:ℝ), ‖A.B z (N+1) x‖) +
      (∫ x in Ioi (0:ℝ), ‖R.B z (N+1) x‖) ≤ M/weight z^(N+1))
    (F : ℝ → ℂ) (left : ∀ x ≤ 0, F x = 0) (cont : Continuous F)
    (decay : IsBigO (cocompact ℝ) (mesh H F) (fun x : ℝ => |x|^(-(2:ℝ))))
    (interior : ℂ)
    (split : ∀ z, aliasIntegral H F z = (if z = 0 then interior else 0) + (A.main z - R.main z)) :
    ‖(∑' n : ℤ, F (n/H)) / (Real.sqrt H:ℂ) -
      ((Real.sqrt H:ℂ)*interior + retained R.smooth R.a H N v - retained A.smooth A.a H N v)‖
      ≤ 4*M*Real.sqrt H/H^(N+1) := by
  let E := fun z => A.main z - R.main z - edges H N (A.Q z) (R.Q z)
  have cancel (z : ℤ) : A.Q z 0 0 = R.Q z 0 0 := by
    rw [A.germ z 0 (Nat.zero_le _),R.germ z 0 (Nat.zero_le _)]
    simp only [boundary,stages,scalar,val,A.origin,R.origin,constantA (v+z),constantR (v+z),match0]
  obtain ⟨s,b⟩ := sum_remainder hn hh hm E (fun z =>
    paired_estimate hh (A.chain z) (R.chain z) (cancel z) (mass z))
  have hs : HasSum (aliasIntegral H F) (interior + (R.coeffSum - A.coeffSum) + ∑' z, E z) := by
    apply (((hasSum_ite_eq (0:ℤ) interior).add ((R.sum hd gap).sub (A.sum hd gap))).add
      s.of_norm.hasSum).congr_fun
    intro z
    rw [split]
    unfold E edges
    simp_rw [sub_div,Finset.sum_sub_distrib]
    ring
  rw [poisson hh F left cont decay hs.summable,hs.tsum_eq]
  change ‖_ - (Real.sqrt H*interior + Real.sqrt H*R.coeffSum -
    Real.sqrt H*A.coeffSum)‖ ≤ _
  convert b using 2
  ring

end Expansion
end Chirp
#print axioms Chirp.Expansion.scaled_transform
#print axioms Chirp.Expansion.poisson
#print axioms Chirp.Expansion.Side.sum
#print axioms Chirp.Expansion.expansion
