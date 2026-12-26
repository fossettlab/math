import CountEmbedding
import ChirpTaps
import Agreement

open Module MeasureTheory Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Counts
open Forecast Expansion

def front (H : ℕ) : Fin H ↪ Fin (2*H) :=
  ⟨Fin.castLE (by omega),Fin.castLE_injective _⟩

def back (H : ℕ) : Fin H ↪ Fin (2*H) :=
  (front H).trans Fin.revPerm.toEmbedding

/-- The H by H matrix from Section 1, with row and column indices starting at zero. -/
def hankel (H : ℕ) (h : ℕ → ℂ) : Signal H →ₗ[ℂ] Signal H :=
  Matrix.toEuclideanLin (Matrix.of fun i s : Fin H => h (i.val + s.val + 1))

variable {H : ℕ}

lemma front_bound (i : Fin (2*H)) (a : i ∉ range (front H)) : H ≤ i.val := by
  by_contra! hi
  exact a ⟨⟨i.val,hi⟩,rfl⟩

theorem sampled_eq (h : ℕ → ℂ) (cut : ∀ s, H < s → h s = 0) :
    sampled H h = embedded (pad (front H)) (pad (back H)) (hankel H h) := by
  apply LinearMap.ext
  intro x
  apply PiLp.ext
  intro i
  rw [embedded,LinearMap.comp_apply,LinearMap.comp_apply,pad_adjoint]
  change sampled H h x i =
    extend (back H) (hankel H h (WithLp.toLp 2 (fun j => x (front H j)))) i
  by_cases a : i ∈ range (back H)
  · obtain ⟨j,rfl⟩ := a
    rw [extend_at]
    simp only [sampled,hankel,Matrix.toEuclideanLin,Matrix.toLpLin_apply,WithLp.ofLp_toLp,
      Matrix.mulVec,dotProduct,Matrix.of_apply]
    symm
    apply Fintype.sum_of_injective (front H) (front H).injective
    · intro s hs
      rw [cut _ (by have := front_bound s hs; omega),zero_mul]
    intro s
    change h (j.val+s.val+1) * x (front H s) =
      h ((front H j).rev.rev.val+s.val+1) * x (front H s)
    rw [Fin.rev_rev]
    rfl
  · have hi := front_bound i.rev (fun ⟨j,hj⟩ => a ⟨j,show (front H j).rev = i by
      rw [hj,Fin.rev_rev]⟩)
    rw [extend_off _ _ _ a]
    simp only [sampled,Matrix.toEuclideanLin,Matrix.toLpLin_apply,WithLp.ofLp_toLp,
      Matrix.mulVec,dotProduct,Matrix.of_apply]
    apply Finset.sum_eq_zero
    intro s _
    rw [cut _ (by omega),zero_mul]

/-- The paper's n_H(t), with the H mathlib singular values counted with multiplicity. -/
def number (α : ℝ) (H : ℕ) (t : ℝ) :=
  Fintype.card {i : Fin H // t < (hankel H (chirpTap α H)).singularValues i.val}

def normalized (α : ℝ) (H : ℕ) (t : ℝ) : ℝ := number α H t / (H:ℝ)

/-- Match the index convention used by the min-max and interlacing proofs. -/
theorem number_eq (α t : ℝ) (H : ℕ) :
    number α H t = Fintype.card (active (hankel H (chirpTap α H)) t) := by
  have e : finrank ℂ (Signal H) = H := by rw [finrank_euclideanSpace,Fintype.card_fin]
  symm
  refine Fintype.card_congr (Equiv.subtypeEquiv (finCongr e) ?_)
  intro i
  rw [sigma_eq_mathlib]
  rfl

theorem sampled_count (α : ℝ) {t : ℝ} (ht : 0 ≤ t) (H : ℕ) :
    Fintype.card (active (sampled H (chirpTap α H)) t) = number α H t := by
  rw [sampled_eq _ (fun s hs => by simp [chirpTap,not_le.mpr hs]),embedded_count _ _ _ ht,number_eq]

end Counts
end Chirp
#print axioms Chirp.Counts.sampled_eq
#print axioms Chirp.Counts.number_eq
#print axioms Chirp.Counts.sampled_count
