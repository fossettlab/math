import Moments
import Endpoint
import Decay
open scoped ContDiff
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Expansion

/-- Finite expressions in a smooth coefficient and (p(u)-w)⁻¹, w=v+z. -/
inductive Term where
  | coeff (a : ℝ → ℂ) (h : ContDiff ℝ ∞ a)
  | pole
  | add (f g : Term)
  | mul (f g : Term)

namespace Term
def val (p : ℝ → ℝ) (u w : ℝ) : Term → ℂ
  | coeff a _ => a u
  | pole => ((p u : ℂ)-w)⁻¹
  | add f g => val p u w f + val p u w g
  | mul f g => val p u w f * val p u w g

def order : Term → ℕ
  | coeff _ _ => 0
  | pole => 1
  | add f g => min f.order g.order
  | mul f g => f.order + g.order

def scalar (c : ℂ) : Term := coeff (fun _ => c) contDiff_const

lemma smoothD {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ → E}
    (h : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (deriv a) :=
  contDiff_iff_contDiffAt.mpr fun _ => h.contDiffAt.derivWithin (by simp)

def du {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) : Term → Term
  | coeff a h => coeff (deriv a) (smoothD h)
  | pole => mul (coeff (fun x => -Complex.ofReal (deriv p x)) (by
      have c : ContDiff ℝ ∞ (deriv p) := smoothD hp
      exact (Complex.ofRealCLM.contDiff.comp c).neg)) (mul pole pole)
  | add f g => add (du hp f) (du hp g)
  | mul f g => add (mul (du hp f) g) (mul f (du hp g))

def dw : Term → Term
  | coeff _ _ => scalar 0
  | pole => mul pole pole
  | add f g => add f.dw g.dw
  | mul f g => add (mul f.dw g) (mul f g.dw)

variable {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)

lemma order_du (f : Term) : f.order ≤ (du hp f).order := by
  induction f <;> simp only [du,order] <;> omega

lemma order_dw (f : Term) : f.order ≤ f.dw.order := by
  induction f <;> simp only [dw,scalar,order] <;> omega

lemma has_du (f : Term) {u w : ℝ} (h : p u ≠ w) :
    HasDerivAt (fun x => f.val p x w) ((du hp f).val p u w) u := by
  induction f with
  | coeff a ha => exact (ha.differentiable (by simp) u).hasDerivAt
  | pole =>
    have nz : (p u : ℂ)-w ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    have hd := (hasDerivAt_inv nz).scomp u ((hp.differentiable (by simp) u).hasDerivAt.ofReal_comp.sub_const (w:ℂ))
    simp only [du,val]
    convert hd using 1 <;> first | rfl | (simp [smul_eq_mul,pow_two])
  | add f g hf hg => exact hf.add hg
  | mul f g hf hg => exact hf.mul hg

lemma has_dw (f : Term) {u w : ℝ} (h : p u ≠ w) :
    HasDerivAt (fun x => f.val p u x) (f.dw.val p u w) w := by
  induction f with
  | coeff a ha => exact hasDerivAt_const _ _
  | pole =>
    have nz : (p u : ℂ)-w ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    have hd := (hasDerivAt_inv nz).scomp w ((hasDerivAt_id' w).ofReal_comp.const_sub (p u : ℂ))
    simp only [dw,val]
    convert hd using 1 <;> first | rfl | (simp [smul_eq_mul,pow_two])
  | add f g hf hg => exact hf.add hg
  | mul f g hf hg => exact hf.mul hg

def next (hp : ContDiff ℝ ∞ p) (f : Term) := mul (scalar (-1)) (du hp (mul (mul f (scalar (2*Real.pi*Complex.I)⁻¹)) pole))

def stages (hp : ContDiff ℝ ∞ p) (a : Term) : ℕ → Term
  | 0 => a
  | n+1 => next hp (stages hp a n)

def boundary (hp : ContDiff ℝ ∞ p) (a : Term) (n : ℕ) := mul (mul (stages hp a n) (scalar (2*Real.pi*Complex.I)⁻¹)) pole

theorem order_boundary (a : Term) (n : ℕ) : n+1 ≤ (boundary hp a n).order := by
  have aux (k : ℕ) : k ≤ (stages hp a k).order := by
    induction k with
    | zero => omega
    | succ k ih =>
      simp only [stages,next,order,scalar,zero_add]
      apply le_trans _ (order_du hp _)
      simp only [order]; omega
  simpa [boundary,order,scalar] using aux n

theorem recurrence (a : Term) (n : ℕ) {u w : ℝ} (h : p u ≠ w) :
    HasDerivAt (fun x => (boundary hp a n).val p x w)
      (-(stages hp a (n+1)).val p u w) u := by
  simpa only [stages,next,scalar,val,neg_one_mul,neg_neg,boundary] using
    has_du hp (boundary hp a n) h

lemma weaken {x C T : ℝ} {m n : ℕ} (hx : x ≤ C/T^m) (hc : 0 ≤ C)
    (ht : 1 ≤ T) (hn : n ≤ m) : x ≤ C/T^n :=
  hx.trans (div_le_div_of_nonneg_left hc (pow_pos (zero_lt_one.trans_le ht) _)
    (pow_le_pow_right₀ ht hn))

theorem uniform (f : Term) {δ : ℝ} (hd : 0 < δ) (K : Set ℝ) (hk : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ K, ∀ w T : ℝ, 1 ≤ T → δ*T ≤ |p u-w| →
      ‖f.val p u w‖ ≤ C/T^f.order := by
  induction f with
  | coeff a ha =>
    obtain ⟨C,bd⟩ := hk.exists_bound_of_continuousOn ha.continuous.continuousOn
    exact ⟨max C 0,le_max_right _ _,fun u hu _ _ _ _ => by
      simpa [val,order] using (bd u hu).trans (le_max_left C 0)⟩
  | pole =>
    refine ⟨δ⁻¹,by positivity,fun u _ w T ht h => ?_⟩
    have ht' : 0 < T := by linarith
    rw [val,norm_inv,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,order,pow_one,
      div_eq_mul_inv,← mul_inv]
    exact one_div_le_one_div_of_le (by positivity) h |> fun k => by simpa using k
  | add f g hf hg =>
    obtain ⟨C,hc,bc⟩ := hf
    obtain ⟨D,hd',bd⟩ := hg
    refine ⟨C+D,by positivity,fun u hu w T ht h => ?_⟩
    rw [val,order,add_div]
    exact (norm_add_le _ _).trans (add_le_add
      (weaken (bc u hu w T ht h) hc ht (min_le_left _ _))
      (weaken (bd u hu w T ht h) hd' ht (min_le_right _ _)))
  | mul f g hf hg =>
    obtain ⟨C,hc,bc⟩ := hf
    obtain ⟨D,hd',bd⟩ := hg
    refine ⟨C*D,by positivity,fun u hu w T ht h => ?_⟩
    have ht' : 0 < T := by linarith
    rw [val,order,norm_mul,pow_add,← div_mul_div_comm]
    exact mul_le_mul (bc u hu w T ht h) (bd u hu w T ht h) (norm_nonneg _) (by positivity)

def jet (f : Term) : ℕ → Term
  | 0 => f
  | n+1 => (jet f n).dw

lemma order_jet (f : Term) (n : ℕ) : f.order ≤ (f.jet n).order := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (order_dw _)

def weight (z : ℤ) : ℝ := 1+|(z:ℝ)|

theorem alias_decay (a : Term) {δ : ℝ} (hd : 0 < δ) (t n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, ∀ z : ℤ, δ*weight z ≤ |p 0-(v+z)| →
      ‖((boundary hp a t).jet n).val p 0 (v+z)‖ ≤ C/(weight z)^(t+1) := by
  obtain ⟨C,hc,b⟩ := uniform (p := p) ((boundary hp a t).jet n) hd {0} isCompact_singleton
  refine ⟨C,hc,fun v z hz => ?_⟩
  have hw : 1 ≤ weight z := le_add_of_nonneg_right (abs_nonneg _)
  exact weaken (b 0 rfl _ _ hw hz) hc hw ((order_boundary hp a t).trans (order_jet _ _))

def total (p : ℝ → ℝ) (f : Term) (v : ℝ) :=
  ∫ z : ℤ, f.val p 0 (v+z) ∂Measure.count

theorem boundary_series (a : Term) {δ : ℝ} (hd : 0 < δ) {U : Set ℝ} (hu : IsOpen U)
    (gap : ∀ v ∈ U, ∀ z : ℤ, δ*weight z ≤ |p 0-(v+z)|) {t : ℕ} (ht : 0 < t) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ U,
      let F := fun z : ℤ => ((boundary hp a t).jet n).val p 0 (v+z)
      Summable (fun z => ‖F z‖) ∧
      iteratedDeriv n (total p (boundary hp a t)) v = ∑' z, F z ∧
      ‖iteratedDeriv n (total p (boundary hp a t)) v‖ ≤ C ∧
      HasDerivAt (iteratedDeriv n (total p (boundary hp a t)))
        (iteratedDeriv (n+1) (total p (boundary hp a t)) v) v := by
  let G := fun k (v : ℝ) (z : ℤ) => ((boundary hp a t).jet k).val p 0 (v+z)
  have dom (k : ℕ) : ∃ W : ℤ → ℝ, Integrable W Measure.count ∧
      ∀ v ∈ U, ∀ z, ‖G k v z‖ ≤ W z := by
    obtain ⟨C,hc,b⟩ := alias_decay hp a hd t k
    let W := fun z => C/weight z^(t+1)
    have nn (z : ℤ) : 0 ≤ W z := by unfold W weight; positivity
    have s := lattice_bound (H := 1) le_rfl hc ht W nn (fun _ => le_rfl)
    exact ⟨W,integrable_count_iff.mpr (by simpa only [Real.norm_eq_abs,abs_of_nonneg (nn _)]
      using s.1),fun v hv z => b v z (gap v hv z)⟩
  have diff (k : ℕ) (v : ℝ) (hv : v ∈ U) (z : ℤ) :
      HasDerivAt (fun w => G k w z) (G (k+1) v z) v := by
    have ne : p 0 ≠ v+z := sub_ne_zero.mp (abs_pos.mp
      (lt_of_lt_of_le (by unfold weight; positivity) (gap v hv z)))
    have e := (has_dw ((boundary hp a t).jet k) ne).scomp v ((hasDerivAt_id' v).add_const (z:ℝ))
    simpa only [one_smul,Function.comp_def,G,jet] using! e
  obtain ⟨C,hc,b⟩ := alias_decay hp a hd t n
  refine ⟨4*C,by positivity,?_⟩
  intro v hv
  have e := parameter hu G (μ := Measure.count)
    (fun _ _ _ => (measurable_of_countable _).aestronglyMeasurable) dom diff n hv
  have s := lattice_bound (H := 1) le_rfl hc ht (fun z => ‖G n v z‖)
    (fun _ => norm_nonneg _) (fun z => b v z (gap v hv z))
  have id : iteratedDeriv n (total p (boundary hp a t)) v = ∑' z, G n v z := by
    refine e.trans ?_
    simpa [Measure.real] using integral_countable (integrable_count_iff.mpr s.1)
  refine ⟨s.1,id,?_,?_⟩
  · rw [id]
    exact (norm_tsum_le_tsum_norm s.1).trans (by simpa using s.2)
  have eq (k : ℕ) (w : ℝ) (hw : w ∈ U) :
      iteratedDeriv k (total p (boundary hp a t)) w = ∫ z, G k w z ∂Measure.count :=
    parameter hu G (μ := Measure.count)
      (fun _ _ _ => (measurable_of_countable _).aestronglyMeasurable) dom diff k hw
  obtain ⟨Y,hi,c⟩ := dom (n+1)
  rw [eq (n+1) v hv]
  apply HasDerivAt.congr_of_eventuallyEq _ (eventually_of_mem (hu.mem_nhds hv) (eq n))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G n) (F' := G (n+1))
    (hu.mem_nhds hv) (Eventually.of_forall fun _ => (measurable_of_countable _).aestronglyMeasurable)
    (integrable_count_iff.mpr s.1) (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun x w hw => c w hw x) hi
    (Eventually.of_forall fun x w hw => diff n w hw x)).2
end Term

end Expansion
end Chirp
#print axioms Chirp.Expansion.Term.recurrence
#print axioms Chirp.Expansion.Term.order_boundary
#print axioms Chirp.Expansion.Term.uniform
#print axioms Chirp.Expansion.Term.alias_decay
#print axioms Chirp.Expansion.Term.boundary_series
