import CausalSites

open Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Causal
open ContinuousLinearMap Expansion Paths Counts
open scoped ComplexConjugate
local notation "δ₀" => impulse 0

variable {M : ℕ} {p : Fin M → ℤ} {w : Signal M} {T : Op}

/-- A finite Laurent polynomial in the bilateral shift. -/
def poly (p : Fin M → ℤ) (w : Signal M) : Op := ∑ i, w i • S (p i)

lemma poly_apply (p : Fin M → ℤ) (w : Signal M) (y : Lattice) :
    poly p w y = ∑ i, w i • S (p i) y := by
  simp [poly,sum_apply]

lemma poly_at (p : Fin M → ℤ) (w : Signal M) (y : Lattice) (n : ℤ) :
    poly p w y n = ∑ i, w i * y (n-p i) := by
  rw [poly_apply]
  simp only [lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,shift_at,smul_eq_mul]

lemma poly_delta (p : Fin M → ℤ) (w : Signal M) : poly p w δ₀ = put p w := by
  simp only [poly_apply,shift_delta,put_def]

theorem poly_laurent (p : Fin M → ℤ) (w : Signal M) : Laurent (poly p w) := by
  intro k y
  rw [poly_apply,poly_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,shift_add,shift_add,add_comm]

lemma Laurent.poly_comm (h : Laurent T) (p : Fin M → ℤ) (w : Signal M) (y : Lattice) :
    T (poly p w y) = poly p w (T y) := by
  rw [poly_apply,poly_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,h]

/-- A nonzero polynomial cannot annihilate a sequence supported
on a right half-line. Use the earliest nonzero product. -/
theorem poly_cancel (e : Function.Injective p) (u : w ≠ 0) {y : Lattice}
    (h : From y 1) (s : poly p w y = 0) : y = 0 := by
  let I := Finset.univ.filter fun i => w i ≠ 0
  have o : I.Nonempty := by
    by_contra b
    apply u
    ext i
    by_contra z
    exact b ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩⟩
  obtain ⟨i,a,t⟩ := Finset.exists_min_image I p o
  have hi := (Finset.mem_filter.mp a).2
  have k (n : ℕ) : y n = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have l : poly p w y (n+p i) = 0 := by rw [s]; rfl
      rw [poly_at,Finset.sum_eq_single i,add_sub_cancel_right] at l
      · exact (mul_eq_zero.mp l).resolve_left hi
      · intro j _ hj
        by_cases g : w j = 0
        · rw [g,zero_mul]
        have lt := (t j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g⟩)).lt_of_ne
          (fun r => hj (e r.symm))
        have z : y (n+p i-p j) = 0 := by
          by_cases f : (n:ℤ)+p i-p j < 1
          · exact h _ f
          simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ (n:ℤ)+p i-p j)] using
            ih ((n:ℤ)+p i-p j).toNat (by omega)
        rw [z,mul_zero]
      · simp
  apply lp.ext
  funext i
  change y i = 0
  by_cases f : i < 1
  · exact h i f
  simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ i)] using k i.toNat

end Causal
end Chirp
#print axioms Chirp.Causal.poly_laurent
#print axioms Chirp.Causal.Laurent.poly_comm
#print axioms Chirp.Causal.poly_cancel
