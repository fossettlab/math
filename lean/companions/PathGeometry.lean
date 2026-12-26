import PathSingle
import AppendixA

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast
open Rect Expansion

variable {q y v α : ℝ} {I O : Finset ℤ} {k n : ℕ}

/-- Zero-based index of the last common position. -/
def lastIndex (I O : Finset ℤ) := (I ∩ O).card - 1

lemma Shape.index_eq (s : Shape I O n) : lastIndex I O = n := by
  rw [lastIndex,s.common,segment,Int.card_Ico]
  omega

lemma Shape.length (s : Shape I O n) : (I ∩ O).card = n+1 := by
  rw [s.common,segment,Int.card_Ico]
  omega

theorem physical_shape (hp : 0 < q) (ht : q ≤ 1) (hy : y ∈ Ioo 0 q) :
    let A := labels 0 q y
    let B := labels (-1) q y
    Shape A B (lastIndex A B) := by
  intro A B
  let m : ℤ := ⌈(1-y)/q⌉
  have mp : 0 < m := Int.ceil_pos.mpr (div_pos (by linarith [hy.2]) hp)
  let a := m.toNat-1
  have bound (i : ℤ) : y+i*q < 1 ↔ i ≤ (a:ℤ) := by
    have e : i < m ↔ (i:ℝ) < (1-y)/q := Int.lt_ceil
    rw [lt_div_iff₀ hp] at e
    have h : i < m ↔ i ≤ a := by unfold a; omega
    rw [← h,e]; constructor <;> intro t <;> linarith
  have s : Shape A B a := by
    constructor
    · intro i hi
      have e := ((mem_labels hp).mp hi).1
      by_contra! neg
      have b : (i:ℝ) ≤ -1 := by exact_mod_cast (show i ≤ -1 by omega)
      nlinarith [hy.2]
    · intro i hi
      apply (bound i).mp
      linarith [((mem_labels hp).mp hi).2]
    · intro i l u
      rw [mem_labels hp,mem_Ico]
      have pos : 0 ≤ (i:ℝ)*q := mul_nonneg (by exact_mod_cast l) hp.le
      constructor <;> linarith [hy.1,(bound i).mpr u]
    · intro i l u
      rw [mem_labels hp,mem_Ico]
      have pos : 0 ≤ (i:ℝ)*q := mul_nonneg (by exact_mod_cast l) hp.le
      constructor <;> linarith [hy.1,(bound i).mpr u]
  rwa [s.index_eq]

/-- Inactive frequencies have one common position. A nonzero return
implies k ≤ m. Both statements use the actual common label count. -/
theorem geometry (ha : 0 < α) (ht : α < 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (hy : y ∈ Ioo 0 (speedAt α v))
    (i : labels 0 (speedAt α v) y = I) (o : labels (-1) (speedAt α v) y = O) :
    Shape I O (lastIndex I O) ∧ (0 < lastIndex I O → v < α) ∧
      (∀ k : ℕ, k * speedAt α v < 1 → k ≤ lastIndex I O+1) := by
  obtain ⟨l,u⟩ := speed_domain ha ht hv
  have hp := hv.1.trans_le l
  have s := physical_shape hp u hy
  dsimp only at s
  rw [i,o] at s
  refine ⟨s,?_,?_⟩
  · intro h
    by_contra! ne
    have b := s.output 1 (by norm_num) (by omega)
    rw [← o,mem_labels hp] at b
    have a : speedAt α v = 1 := if_neg (not_lt.mpr ne)
    rw [a] at b
    norm_num at b
    linarith [hy.1,b.2]
  intro k a
  by_contra! h
  let j : ℤ := k-1
  have t : 0 ≤ (j:ℝ) := by exact_mod_cast (show (0:ℤ) ≤ j by dsimp [j]; omega)
  have m : j ∈ O := by
    rw [← o,mem_labels hp,mem_Ico]
    refine ⟨by linarith [hy.1,mul_nonneg t hp.le],?_⟩
    unfold j
    push_cast
    linarith [hy.2]
  have := s.last j m
  dsimp [j] at this
  omega

end Paths
end Chirp
#print axioms Chirp.Paths.Shape.length
#print axioms Chirp.Paths.physical_shape
#print axioms Chirp.Paths.geometry
