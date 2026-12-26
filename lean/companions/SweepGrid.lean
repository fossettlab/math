import FrequencyGrid

open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Rect
open Expansion
open scoped Classical

def center (α : ℝ) (J : Seg) := speedAt α J.mid

lemma speed_domain {α v : ℝ} (ha : 0 < α) (lt : α < 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    v ≤ speedAt α v ∧ speedAt α v ≤ 1 := by
  unfold speedAt
  split
  · exact ⟨(le_div_iff₀ ha).mpr (mul_le_of_le_one_right hv.1.le lt.le),
      (div_le_one ha).mpr (by linarith)⟩
  · exact ⟨hv.2.le,le_rfl⟩

namespace Plan
variable {α η : ℝ} {k : ℕ} (P : Plan α k) {J I : Seg} {v y w : ℝ} {a : ℤ}

def part (J : Seg) := J.trim P.d
def base (I : Seg) := I.trim P.h
def cells (J : Seg) := times (center α J) P.S P.h
def allowed := Finset.Icc (-(P.S:ℤ)) P.S

lemma parameters : 0 < α ∧ α < 1 ∧ P.G.s < 1 :=
  ⟨P.G.active.pos,P.G.hr.trans P.G.below,
    (P.G.st.trans_lt P.G.active.hi).trans (P.G.hr.trans P.G.below)⟩

lemma outer (hj : J ∈ P.F) : P.G.s ≤ J.lo ∧ J.fits 0 1 ∧ J.hi < 1 ∧
    (J.hi < α ∨ α < J.lo) := by
  have e := P.parameters
  have hs := P.G.active.lo
  rcases P.branch J hj with ⟨l,m,r⟩|⟨l,m,r⟩
  · have u := r.trans_lt P.G.active.hi
    exact ⟨l,⟨hs.le.trans l,m,(u.trans e.2.1).le⟩,u.trans e.2.1,.inl u⟩
  · have u := r.trans_lt P.G.hu
    have v := P.G.hr.trans_le l
    exact ⟨P.G.st.trans (P.G.active.hi.trans v).le,⟨(e.1.trans v).le,m,u.le⟩,u,.inr v⟩

lemma part_fits (hj : J ∈ P.F) : (P.part J).fits 0 1 :=
  Seg.trim_fits (P.outer hj).2.1 P.dp.le (P.trim J hj)

lemma part_mem (hv : v ∈ (P.part J).pts) : v ∈ Icc J.lo J.hi := by
  have e := Seg.trim_sub J P.dp.le hv
  exact ⟨e.1,e.2.le⟩

lemma mid (hj : J ∈ P.F) : J.mid ∈ Icc J.lo J.hi := by
  have m := Seg.mid_mem (P.outer hj).2.1
  exact ⟨m.1,m.2.le⟩

lemma speed (hj : J ∈ P.F) (hv : v ∈ Icc J.lo J.hi) :
    0 < speedAt α v ∧ speedAt α v ≤ 1 ∧ 2 < P.K*speedAt α v ∧ 2 < P.S*speedAt α v := by
  obtain ⟨l,_,r,_⟩ := P.outer hj
  have e := l.trans hv.1
  have t : 0 < v := P.G.active.lo.trans_le e
  obtain ⟨h,b⟩ := speed_domain P.parameters.1 P.parameters.2.1 ⟨t,hv.2.trans_lt r⟩
  have u := t.trans_le h
  have z : 2 < P.K*speedAt α v := lt_trans (by norm_num : (2:ℝ)<3)
    (P.large.trans_le (mul_le_mul_of_nonneg_left (e.trans h) (by positivity)))
  exact ⟨u,b,z,z.trans_le (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show P.K ≤ P.S by unfold S; omega)) u.le)⟩

theorem variation (hj : J ∈ P.F) (hv : v ∈ Icc J.lo J.hi) :
    ((P.S:ℝ)+1) * |speedAt α v - center α J| < P.h/4 := by
  have hm := P.mid hj
  have hp := P.hp
  have ha := P.parameters.1
  unfold center speedAt
  rcases (P.outer hj).2.2.2 with l|r
  · rw [if_pos (hv.2.trans_lt l),if_pos (hm.2.trans_lt l),← sub_div,
      abs_div,abs_of_pos ha,← mul_div_assoc,div_lt_iff₀ ha,mul_comm (P.h/4)]
    have b : |v-J.mid| ≤ J.len := by
      unfold Seg.len
      rw [abs_le]
      constructor <;> linarith [hm.1,hm.2,hv.1,hv.2]
    exact (mul_le_mul_of_nonneg_left b (by positivity)).trans_lt (P.narrow J hj)
  · simp only [if_neg (r.trans_le hv.1).not_gt,if_neg (r.trans_le hm.1).not_gt,
      sub_self,abs_zero,mul_zero]
    positivity

lemma movement (hj : J ∈ P.F) (hv : v ∈ Icc J.lo J.hi) (ha : a ∈ P.allowed) :
    |(a:ℝ)*(speedAt α v - center α J)| < P.h/4 := by
  obtain ⟨l,r⟩ := Finset.mem_Icc.mp ha
  have b : |(a:ℝ)| ≤ P.S := abs_le.mpr ⟨by exact_mod_cast l,by exact_mod_cast r⟩
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (b.trans (by linarith)) (abs_nonneg _)).trans_lt
    (P.variation hj hv)

lemma drift (hj : J ∈ P.F) (hv : v ∈ Icc J.lo J.hi) :
    |speedAt α v - center α J| < P.h := by
  have b := P.variation hj hv
  linarith [P.hp,mul_nonneg (Nat.cast_nonneg (α := ℝ) P.S)
    (abs_nonneg (speedAt α v - center α J))]

/-- One cutoff for all the base intervals and labels of a given band. -/
structure Realizes (J : Seg) (D : SweepBand (reflectedPhase α)) : Prop where
  left : D.a = 1-J.hi
  right : D.b = 1-J.lo
  margin : D.h = P.h
  velocity : D.q₀ = center α J
  inRegion : covers D P.G.region
  guards : ∀ a ∈ P.allowed, D.guarded a
  nodes : ∀ {N : ℕ} (i : ZMod N), (i.val:ℝ)/N ∈ (P.part J).pts → D.d (freq i) = 1

theorem realize (hj : J ∈ P.F) :
    ∃ D : SweepBand (reflectedPhase α), P.Realizes J D := by
  obtain ⟨l,_,r,br⟩ := P.outer hj
  have f := P.part_fits hj
  have pd := P.dp
  obtain ⟨D,dl,dr,dh,dc,dq,dn⟩ := make_sweep P.parameters.1
    (P.G.active.lo.trans_le l) (show J.lo < (P.part J).lo by
      simp only [part,Seg.trim]; linarith) f.2.1.le
    (show (P.part J).hi < J.hi by simp only [part,Seg.trim]; linarith) r br P.hp
  have c : D.q₀ = center α J := by
    rw [dc,center,Seg.mid,part,Seg.trim]
    congr 1
    ring
  refine ⟨D,dl,dr,dh,c,?_,?_,fun i hi => dn i ⟨hi.1,hi.2.le⟩⟩
  · intro v hv
    unfold insideBand at hv
    rw [dl,dr] at hv
    have t : v ∈ Icc J.lo J.hi := ⟨by linarith [hv.2],by linarith [hv.1]⟩
    apply (openBands_guard P.G.active P.G.hr P.G.hu).2.1
    rcases P.branch J hj with e|e
    · left; exact Icc_subset_Icc e.1 e.2.2 t
    · right; exact Icc_subset_Icc e.1 e.2.2 t
  · intro a ha x hx
    rw [uIcc_of_le D.hab.le,dl,dr] at hx
    rw [dq,c,dh]
    exact (P.movement hj ⟨by linarith [hx.2],by linarith [hx.1]⟩ ha).le

end Plan

end Rect
end Chirp
#print axioms Chirp.Rect.Plan.variation
#print axioms Chirp.Rect.Plan.realize
