import Segments

open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Rect
open Expansion
open scoped Classical

def borders : Finset ℝ := {-1,0,1,2}

def marks (q : ℝ) (S : ℕ) : Finset ℝ :=
  insert 0 (insert q ((borders ×ˢ Finset.Icc (-(S:ℤ)) S).image
    (fun p => p.1-p.2*q)))

def times (q : ℝ) (S : ℕ) (h : ℝ) :=
  (gaps (marks q S) q).filter fun I => 2*h < I.len

def budget (S : ℕ) : ℝ := 2 + 4*(2*(S:ℝ)+1)

variable {w q y h z : ℝ} {S : ℕ} {a : ℤ} {I J : Seg}

lemma gaps_bound (q : ℝ) (S : ℕ) :
    ((gaps (marks q S) q).card : ℝ) ≤ budget S := by
  have hb : borders.card ≤ 4 := by
    unfold borders
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))))
  have h : (marks q S).card ≤ 2+4*(2*S+1) := by
    unfold marks
    refine (Finset.card_insert_le _ _).trans ?_
    refine (Nat.succ_le_succ (Finset.card_insert_le _ _)).trans ?_
    refine (Nat.succ_le_succ (Nat.succ_le_succ Finset.card_image_le)).trans ?_
    rw [Finset.card_product,Int.card_Icc]
    have e : ((S:ℤ) + 1 - -(S:ℤ)).toNat = 2*S+1 := by omega
    have f := Nat.mul_le_mul_right (2*S+1) hb
    rw [show ((S:ℤ) + 1 - -(S:ℤ)).toNat = _ from e]
    omega
  unfold budget
  exact_mod_cast (gaps_card.trans h : (gaps (marks q S) q).card ≤ _)

lemma time_fits (hi : I ∈ times q S h) (hh : 0 < h) :
    (I.trim h).fits 0 q := by
  obtain ⟨g,w⟩ := Finset.mem_filter.mp hi
  exact Seg.trim_fits (mem_gaps.mp g).2.2.1 hh.le w

lemma time_mid (hi : I ∈ times q S h) (hh : 0 < h) : I.mid ∈ (I.trim h).pts := by
  have e : (I.trim h).mid = I.mid := by simp only [Seg.trim,Seg.mid]; ring
  rw [← e]
  exact Seg.mid_mem (time_fits hi hh)

lemma time_margins (hi : I ∈ times q S h) (hy : y ∈ (I.trim h).pts) :
    h ≤ y ∧ y < q-h := by
  obtain ⟨l,_,r⟩ := (mem_gaps.mp (Finset.mem_filter.mp hi).1).2.2.1
  simp only [Seg.trim,Seg.pts,mem_Ico] at hy
  constructor <;> linarith [hy.1,hy.2]

lemma time_split (q : ℝ) (S : ℕ) (hh : 0 < h) :
    splitOn (times q S h) (fun I => I.trim h) := by
  intro I hi J hj ne
  have d := gaps_split I (Finset.mem_filter.mp hi).1 J (Finset.mem_filter.mp hj).1 ne
  simp only [id_eq,Seg.apart] at d
  simp only [Seg.apart,Seg.trim]
  rcases d with d|d
  · left; linarith
  · right; linarith

/-- Any point in the enlarged window lies strictly on the prescribed
side of every cut. This includes marks from outside the base interval. -/
theorem same_side (hi : I ∈ times q S h) (hh : 0 < h)
    (ha : a ∈ Finset.Icc (-(S:ℤ)) S) {t : ℝ} (ht : t ∈ borders)
    (hy : y ∈ (I.trim h).pts) (hz : |z-(y+a*q)| < h) :
    (z < t ∧ I.mid+a*q < t) ∨ (t < z ∧ t < I.mid+a*q) := by
  have mark : t-a*q ∈ marks q S := by
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨(t,a),Finset.mem_product.mpr ⟨ht,ha⟩,rfl⟩
  have cut := (mem_gaps.mp (Finset.mem_filter.mp hi).1).2.2.2 _ mark
  have hm := time_mid hi hh
  simp only [Seg.pts,Seg.trim,mem_Ico] at hm hy
  obtain ⟨l,r⟩ := abs_lt.mp hz
  rcases cut with e|e
  · right; constructor <;> linarith [hm.1,hy.1]
  · left; constructor <;> linarith [hm.2,hy.2]

theorem window_test (hi : I ∈ times q S h) (hh : 0 < h) (hq : 0 < q)
    (ha : a ∈ Finset.Icc (-(S:ℤ)) S) (hw : edge w)
    (hy : y ∈ (I.trim h).pts) (hz : |z-(y+a*q)| < h) :
    z ∈ Ico w (w+2) ↔ a ∈ labels w q I.mid := by
  have l : w ∈ borders := by rcases hw with rfl|rfl <;> simp [borders]
  have r : w+2 ∈ borders := by rcases hw with rfl|rfl <;> norm_num [borders]
  rw [mem_labels hq,mem_Ico,mem_Ico]
  apply and_congr
  · rcases same_side hi hh ha l hy hz with ⟨e,f⟩|⟨e,f⟩
    · exact iff_of_false e.not_ge f.not_ge
    · exact iff_of_true e.le f.le
  · rcases same_side hi hh ha r hy hz with ⟨e,f⟩|⟨e,f⟩
    · exact iff_of_true e f
    · exact iff_of_false e.not_gt f.not_gt

theorem time_separation (hi : I ∈ times q S h) (hj : J ∈ times q S h)
    {x : ℝ} (hx : x ∈ (I.trim h).pts) (hy : y ∈ (J.trim h).pts)
    {b : ℤ} (ne : I ≠ J ∨ a ≠ b) (hq : 0 < q) (hh : 0 < h) :
    h < |(x+a*q)-(y+b*q)| := by
  rcases lt_trichotomy a b with l|e|r
  · have d : (a:ℝ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
    rw [lt_abs]
    right
    nlinarith [(time_margins hi hx).2,(time_margins hj hy).1]
  · subst b
    have dis : I.apart J := gaps_split I (Finset.mem_filter.mp hi).1 J
      (Finset.mem_filter.mp hj).1 (ne.resolve_right (not_not.mpr rfl))
    rw [add_sub_add_right_eq_sub]
    exact lt_trans (by linarith : h < 2*h) (dis.near hx hy)
  · have d : (b:ℝ)+1 ≤ a := by exact_mod_cast (show b+1 ≤ a by omega)
    rw [lt_abs]
    left
    nlinarith [(time_margins hj hy).2,(time_margins hi hx).1]

/-- If a cell is discarded outright it still costs at most 2h. -/
theorem time_loss (hq : 0 < q) (S : ℕ) (hh : 0 < h) :
    q - ∑ I ∈ times q S h, (I.trim h).len ≤ budget S * (2*h) := by
  let T := gaps (marks q S) q
  have e : ∑ I ∈ T, I.len = q := gaps_length (by simp [marks]) (by simp [marks]) hq.le
  unfold times
  rw [Finset.sum_filter]
  calc
    _ = ∑ I ∈ T, (I.len - if 2*h < I.len then (I.trim h).len else 0) := by
      rw [Finset.sum_sub_distrib,e]
    _ ≤ ∑ _I ∈ T, 2*h := by
      apply Finset.sum_le_sum
      intro I _
      rw [Seg.trim_len]
      split <;> linarith
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (gaps_bound _ _) (by positivity)

end Rect
end Chirp
#print axioms Chirp.Rect.same_side
#print axioms Chirp.Rect.window_test
#print axioms Chirp.Rect.time_separation
#print axioms Chirp.Rect.time_loss
