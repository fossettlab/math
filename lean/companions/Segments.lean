import WindowMass

open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Rect
open Expansion
open scoped Classical

structure Seg where
  lo : ℝ
  hi : ℝ
  deriving DecidableEq

namespace Seg

def len (I : Seg) := I.hi-I.lo
def mid (I : Seg) := (I.lo+I.hi)/2
def pts (I : Seg) := Ico I.lo I.hi
def trim (I : Seg) (d : ℝ) : Seg := ⟨I.lo+d,I.hi-d⟩
def fits (I : Seg) (a b : ℝ) := a ≤ I.lo ∧ I.lo < I.hi ∧ I.hi ≤ b
def apart (I J : Seg) := I.hi ≤ J.lo ∨ J.hi ≤ I.lo

variable {I J : Seg} {x y d a b : ℝ}

lemma length (h : I.fits a b) : 0 < I.len := sub_pos.mpr h.2.1
lemma mid_mem (h : I.fits a b) : I.mid ∈ I.pts := by
  unfold pts mid
  constructor <;> linarith [h.2.1]

lemma inside (h : I.fits a b) : I.pts ⊆ Ico a b := Ico_subset_Ico h.1 h.2.2

lemma trim_len (I : Seg) (d : ℝ) : (I.trim d).len = I.len-2*d := by
  simp only [trim,len]
  ring

lemma trim_fits (h : I.fits a b) (hd : 0 ≤ d) (e : 2*d < I.len) :
    (I.trim d).fits a b := by
  unfold len at e
  simp only [fits,trim]
  exact ⟨by linarith [h.1],by linarith,by linarith [h.2.2]⟩

lemma trim_sub (I : Seg) (hd : 0 ≤ d) : (I.trim d).pts ⊆ I.pts :=
  Ico_subset_Ico (le_add_of_nonneg_right hd) (sub_le_self _ hd)

lemma apart.near (h : I.apart J) (hx : x ∈ (I.trim d).pts)
    (hy : y ∈ (J.trim d).pts) : 2*d < |x-y| := by
  simp only [pts,trim,mem_Ico] at hx hy
  rw [lt_abs]
  rcases h with h|h
  · right; linarith
  · left; linarith

lemma apart.disjoint (h : I.apart J) : Disjoint I.pts J.pts := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases h with e|e
  · exact hx.2.not_ge (e.trans hy.1)
  · exact hy.2.not_ge (e.trans hx.1)

end Seg

variable {ι : Type} {s : Finset ι} {T : ι → Seg} {x : ℝ}
def splitOn (s : Finset ι) (T : ι → Seg) :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (T i).apart (T j)

def paint (s : Finset ι) (T : ι → Seg) (f : ι → ℝ) (x : ℝ) :=
  ∑ i ∈ s, (T i).pts.indicator (fun _ => f i) x

lemma paint_on (dis : splitOn s T) {i : ι} (hi : i ∈ s) (hx : x ∈ (T i).pts)
    (f : ι → ℝ) : paint s T f x = f i := by
  rw [paint,Finset.sum_eq_single_of_mem i hi,indicator_of_mem hx]
  exact fun j hj ne => indicator_of_notMem
    (fun h => Set.disjoint_left.mp (dis j hj i hi ne).disjoint h hx) _

lemma paint_off (h : ∀ i ∈ s, x ∉ (T i).pts) (f : ι → ℝ) : paint s T f x = 0 :=
  Finset.sum_eq_zero fun i hi => indicator_of_notMem (h i hi) _

lemma const_int (a b c : ℝ) : IntegrableOn (fun _ => c) (Ico a b) :=
  integrableOn_const (by simp [Real.volume_Ico])

theorem paint_integral {a b : ℝ} (h : ∀ i ∈ s, (T i).fits a b) (f : ι → ℝ) :
    IntegrableOn (paint s T f) (Ico a b) ∧
    (∫ x in Ico a b, paint s T f x) = ∑ i ∈ s, (T i).len * f i := by
  have e (i : ι) (_ : i ∈ s) : Integrable ((T i).pts.indicator (fun _ => f i))
      (volume.restrict (Ico a b)) := (const_int a b _).indicator measurableSet_Ico
  refine ⟨integrable_finsetSum s e,?_⟩
  unfold paint
  rw [integral_finsetSum s e]
  apply Finset.sum_congr rfl
  intro i hi
  have t := h i hi
  rw [setIntegral_indicator (show MeasurableSet (T i).pts from measurableSet_Ico),inter_eq_self_of_subset_right (Seg.inside t),
    setIntegral_const,Seg.pts,Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr t.2.1.le),smul_eq_mul]
  rfl

/-- Consecutive cuts. Keeping the untrimmed cells here makes their total
length exact even when a later margin eliminates a whole cell. -/
def gaps (P : Finset ℝ) (q : ℝ) :=
  ((P ×ˢ P).image (fun p => Seg.mk p.1 p.2)).filter fun I =>
    I.fits 0 q ∧ ∀ z ∈ P, z ≤ I.lo ∨ I.hi ≤ z

variable {P : Finset ℝ} {q : ℝ} {I J : Seg}

theorem mem_gaps :
    I ∈ gaps P q ↔ I.lo ∈ P ∧ I.hi ∈ P ∧ I.fits 0 q ∧ ∀ z ∈ P, z ≤ I.lo ∨ I.hi ≤ z := by
  rw [gaps,Finset.mem_filter]
  constructor
  · rintro ⟨h,e⟩
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := Finset.mem_image.mp h
    exact ⟨(Finset.mem_product.mp hp).1,(Finset.mem_product.mp hp).2,e⟩
  · rintro ⟨l,r,e⟩
    exact ⟨Finset.mem_image.mpr ⟨(I.lo,I.hi),Finset.mem_product.mpr ⟨l,r⟩,rfl⟩,e⟩

lemma gap_order (hi : I ∈ gaps P q) (hj : J ∈ gaps P q) (h : I.lo < J.lo) :
    I.hi ≤ J.lo :=
  ((mem_gaps.mp hi).2.2.2 J.lo (mem_gaps.mp hj).1).resolve_left h.not_ge

lemma gap_unique (hi : I ∈ gaps P q) (hj : J ∈ gaps P q) (h : I.lo = J.lo) :
    I = J := by
  obtain ⟨_,ri,fi,bi⟩ := mem_gaps.mp hi
  obtain ⟨_,rj,fj,bj⟩ := mem_gaps.mp hj
  have e : I.hi = J.hi := le_antisymm
    ((bi J.hi rj).resolve_left (by linarith [fj.2.1]))
    ((bj I.hi ri).resolve_left (by linarith [fi.2.1]))
  cases I; cases J; congr

lemma gaps_split : splitOn (gaps P q) id := by
  intro i hi j hj ne
  rcases lt_trichotomy i.lo j.lo with l|e|r
  · exact .inl (gap_order hi hj l)
  · exact (ne (gap_unique hi hj e)).elim
  · exact .inr (gap_order hj hi r)

lemma gaps_card : (gaps P q).card ≤ P.card :=
  Finset.card_le_card_of_injOn Seg.lo (fun _ hi => (mem_gaps.mp hi).1)
    fun _ hi _ hj e => gap_unique hi hj e

theorem gaps_cover (l : 0 ∈ P) (r : q ∈ P) (hx : x ∈ Ico 0 q) :
    ∃ I ∈ gaps P q, x ∈ I.pts := by
  obtain ⟨a,ha,ma⟩ := Finset.exists_max_image (P.filter (· ≤ x)) id
    ⟨0,Finset.mem_filter.mpr ⟨l,hx.1⟩⟩
  obtain ⟨b,hb,mb⟩ := Finset.exists_min_image (P.filter (x < ·)) id
    ⟨q,Finset.mem_filter.mpr ⟨r,hx.2⟩⟩
  obtain ⟨al,ax⟩ := Finset.mem_filter.mp ha
  obtain ⟨br,xb⟩ := Finset.mem_filter.mp hb
  refine ⟨⟨a,b⟩,mem_gaps.mpr ⟨al,br,⟨ma _ (Finset.mem_filter.mpr ⟨l,hx.1⟩),ax.trans_lt xb,
    mb _ (Finset.mem_filter.mpr ⟨r,hx.2⟩)⟩,?_⟩,ax,xb⟩
  intro z hz
  rcases le_or_gt z x with h|h
  · exact .inl (ma _ (Finset.mem_filter.mpr ⟨hz,h⟩))
  · exact .inr (mb _ (Finset.mem_filter.mpr ⟨hz,h⟩))

theorem gaps_length (l : 0 ∈ P) (r : q ∈ P) (hq : 0 ≤ q) :
    ∑ I ∈ gaps P q, I.len = q := by
  have f : ∀ I ∈ gaps P q, (id I).fits 0 q := fun _ h => (mem_gaps.mp h).2.2.1
  have e := (paint_integral f (fun _ => 1)).2
  have eq : EqOn (paint (gaps P q) id (fun _ => 1)) (fun _ => 1) (Ico 0 q) := by
    intro x hx
    obtain ⟨i,hi,t⟩ := gaps_cover l r hx
    exact paint_on gaps_split hi t _
  rw [setIntegral_congr_fun measurableSet_Ico eq,setIntegral_const,Real.volume_real_Ico] at e
  simpa [max_eq_left hq] using e.symm

end Rect
end Chirp
#print axioms Chirp.Rect.paint_integral
#print axioms Chirp.Rect.gaps_cover
#print axioms Chirp.Rect.gaps_length
