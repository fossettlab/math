import SamplePacket

open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Rect
open Expansion
open scoped Classical

/-- Input and output windows are [w,w+2) for w = 0 and -1, respectively. -/
def edge (w : ℝ) := w = 0 ∨ w = -1

def labels (w q y : ℝ) : Finset ℤ :=
  Finset.Ico ⌈(w-y)/q⌉ ⌈(w+2-y)/q⌉

def weight (w q y : ℝ) : ℝ := (labels w q y).card

variable {w q y : ℝ} {K : ℕ} {a : ℤ}

theorem mem_labels (hq : 0 < q) :
    a ∈ labels w q y ↔ y + a*q ∈ Ico w (w+2) := by
  rw [labels,Finset.mem_Ico,Int.ceil_le,Int.lt_ceil,div_le_iff₀ hq,lt_div_iff₀ hq,mem_Ico]
  constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith

theorem label_bound (hw : edge w) (hq : 0 < q) (h₁ : q ≤ 1) (hy : y ∈ Ico 0 q)
    (hk : 2 < K*q) (ha : a ∈ labels w q y) : -(K:ℤ) ≤ a ∧ a ≤ K := by
  obtain ⟨l,r⟩ := (mem_labels hq).mp ha
  have hl : -(K:ℝ) ≤ a := by
    apply le_of_mul_le_mul_right _ hq
    rw [neg_mul]
    rcases hw with rfl|rfl <;> linarith [hy.2]
  have hr : (a:ℝ) ≤ K := by
    apply le_of_mul_le_mul_right _ hq
    rcases hw with rfl|rfl <;> linarith [hy.1]
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hr⟩

lemma weight_le (hw : edge w) (hq : 0 < q) (h₁ : q ≤ 1) (hy : y ∈ Ico 0 q)
    (hk : 2 < K*q) : weight w q y ≤ 2*(K:ℝ)+1 := by
  have h : labels w q y ⊆ Finset.Icc (-(K:ℤ)) K :=
    fun _ ha => Finset.mem_Icc.mpr (label_bound hw hq h₁ hy hk ha)
  have b := Finset.card_le_card h
  rw [Int.card_Icc] at b
  unfold weight
  exact_mod_cast (show (labels w q y).card ≤ 2*K+1 by omega)

lemma edge_bounds (hw : edge w) : -1 ≤ w ∧ w ≤ 0 := by
  rcases hw with rfl|rfl <;> norm_num

/-- Count the labels by adjacent translates. The finite bound may depend
on q here, so the identity is valid arbitrarily close to zero velocity. -/
theorem window_mass (hw : edge w) (hq : 0 < q) (h₁ : q ≤ 1) :
    IntegrableOn (weight w q) (Ico 0 q) ∧ (∫ y in Ico 0 q, weight w q y) = 2 := by
  obtain ⟨K,k⟩ := exists_nat_gt (2/q)
  have hk := (div_lt_iff₀ hq).mp k
  let d := fun i : ℕ => ((i:ℝ)-K)*q
  let f := (Ico w (w+2)).indicator (fun _ => (1:ℝ))
  let g := fun (i : ℕ) (y : ℝ) => f (y+d i)
  let R := Finset.range (2*K+1)
  have hf : Integrable f := (integrableOn_const (C := (1:ℝ)) (by simp [Real.volume_Ico])).integrable_indicator measurableSet_Ico
  have hi (i : ℕ) (_ : i ∈ R) : Integrable (g i) (volume.restrict (Ico 0 q)) :=
    (hf.comp_add_right (d i)).integrableOn
  have eq : EqOn (fun y => ∑ i ∈ R, g i y) (weight w q) (Ico 0 q) := by
    intro y hy
    let P := fun i : ℕ => y + d i ∈ Ico w (w+2)
    have e (i : ℕ) : P i ↔ (i:ℤ)-K ∈ labels w q y := by
      rw [mem_labels hq]
      simp only [P,d,Int.cast_sub,Int.cast_natCast]
    have card : (R.filter P).card = (labels w q y).card := by
      apply Finset.card_bij (fun (i : ℕ) _ => (i:ℤ)-K)
      · exact fun i h => (e i).mp (Finset.mem_filter.mp h).2
      · intros; omega
      intro j hj
      obtain ⟨l,r⟩ := label_bound hw hq h₁ hy hk hj
      have a : ((j+K).toNat:ℤ)-K = j := by omega
      exact ⟨(j+K).toNat,Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega),(e _).mpr (by rwa [a])⟩,a⟩
    change (∑ i ∈ R, g i y) = ((labels w q y).card:ℝ)
    rw [← card,← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : P i
    · exact (indicator_of_mem h _).trans (if_pos h).symm
    · exact (indicator_of_notMem h _).trans (if_neg h).symm
  refine ⟨IntegrableOn.congr_fun (integrable_finsetSum R hi) eq measurableSet_Ico,?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ico eq,integral_finsetSum R hi]
  have step (i : ℕ) : (∫ y in Ico 0 q, g i y) = ∫ t in d i..d (i+1), f t := by
    rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hq.le]
    unfold g
    rw [intervalIntegral.integral_comp_add_right,zero_add,show q+d i = d (i+1) by
      unfold d; push_cast; ring]
  simp_rw [step]
  unfold R
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hf.intervalIntegrable)]
  have l : d 0 ≤ w := by unfold d; simp; linarith [(edge_bounds hw).1]
  have r : w+2 ≤ d (2*K+1) := by
    unfold d; push_cast; nlinarith [(edge_bounds hw).2]
  have sub : Ico w (w+2) ⊆ Ico (d 0) (d (2*K+1)) := Ico_subset_Ico l r
  rw [intervalIntegral.integral_of_le (by linarith),← integral_Ico_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Ico,inter_eq_self_of_subset_right sub,setIntegral_const,
    Real.volume_real_Ico,smul_eq_mul,mul_one]
  simp

end Rect
end Chirp
#print axioms Chirp.Rect.mem_labels
#print axioms Chirp.Rect.label_bound
#print axioms Chirp.Rect.window_mass
