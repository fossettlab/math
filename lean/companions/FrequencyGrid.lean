import TimeMass

open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Rect
open Expansion
open scoped Classical

/-- Subdivide before trimming. Neighboring open enlargements may share a
boundary point in their closures, while their interiors are disjoint. -/
theorem mesh {a b r : ℝ} (h : a < b) (hr : 0 < r) :
    ∃ F : Finset Seg, (∀ J ∈ F, J.fits a b ∧ J.len < r) ∧ splitOn F id ∧
      ∑ J ∈ F, J.len = b-a := by
  obtain ⟨N,n⟩ := exists_nat_gt ((b-a)/r)
  have hn : (0:ℝ) < N := lt_trans (by positivity) n
  let d := (b-a)/N
  have hd : 0 < d := by unfold d; positivity
  have e : (N:ℝ)*d = b-a := by unfold d; field_simp
  have dr : d < r := (div_lt_iff₀ hn).mpr (by linarith [(div_lt_iff₀ hr).mp n])
  let j := fun i : ℕ => Seg.mk (a+i*d) (a+(i+1:ℝ)*d)
  have len (i : ℕ) : (j i).len = d := by unfold Seg.len j; dsimp; ring
  have sep (i k : ℕ) (ik : i < k) : (j i).hi ≤ (j k).lo := by
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show i+1 ≤ k from ik) : (i:ℝ)+1 ≤ k) hd.le) a
  have inj : Function.Injective j := by
    intro i k eq
    have he := congrArg Seg.lo eq
    simp only [j,add_right_inj,mul_left_inj' hd.ne',Nat.cast_inj] at he
    exact he
  refine ⟨(Finset.range N).image j,?_,?_,?_⟩
  · intro J hJ
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hJ
    have sl := sep i N (Finset.mem_range.mp hi)
    have hi' : (j N).lo = b := by simp [j,e]
    refine ⟨⟨le_add_of_nonneg_right (by change 0 ≤ (i:ℝ)*d; positivity),
      sub_pos.mp ((len i).symm ▸ hd : 0 < (j i).len),sl.trans_eq hi'⟩,(len i).trans_lt dr⟩
  · intro J hJ K hK ne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hJ
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hK
    rcases lt_or_gt_of_ne (show i ≠ k from fun h => ne (h ▸ rfl)) with g|g
    · exact Or.inl (sep i k g)
    · exact Or.inr (sep k i g)
  · rw [Finset.sum_image inj.injOn]
    simp only [len,Finset.sum_const,Finset.card_range,nsmul_eq_mul,e]

lemma both_mesh {a b c d r : ℝ} (ab : a < b) (bc : b < c) (cd : c < d) (hr : 0 < r) :
    ∃ F : Finset Seg, (∀ J ∈ F, (J.fits a b ∨ J.fits c d) ∧ J.len < r) ∧ splitOn F id ∧
      ∑ J ∈ F, J.len = (b-a)+(d-c) := by
  obtain ⟨U,hu,su,u⟩ := mesh ab hr
  obtain ⟨V,hv,sv,v⟩ := mesh cd hr
  have gap (i) (hi : i ∈ U) (j) (hj : j ∈ V) : i.hi < j.lo :=
    ((hu i hi).1.2.2.trans_lt bc).trans_le (hv j hj).1.1
  have dis : Disjoint U V := Finset.disjoint_left.mpr fun i h g =>
    (gap i h i g).not_ge (hu i h).1.2.1.le
  refine ⟨U ∪ V,?_,?_,by rw [Finset.sum_union dis,u,v]⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with h|h
    · exact ⟨Or.inl (hu i h).1,(hu i h).2⟩
    · exact ⟨Or.inr (hv i h).1,(hv i h).2⟩
  intro i hi j hj ne
  rcases Finset.mem_union.mp hi with h|h <;> rcases Finset.mem_union.mp hj with g|g
  · exact su i h j g ne
  · exact Or.inl (gap i h j g).le
  · exact Or.inr (gap j g i h).le
  · exact sv i h j g ne

lemma trim_choice (F : Finset Seg) {x : ℝ} (hx : 0 < x)
    (pos : ∀ J ∈ F, 0 < J.len) :
    ∃ d : ℝ, 0 < d ∧ (∀ J ∈ F, 2*d < J.len) ∧ (F.card:ℝ)*(2*d) < x := by
  let R := insert (x/(F.card+1)) (F.image Seg.len)
  have mem : x/(F.card+1) ∈ R := Finset.mem_insert_self _ _
  have p : ∀ r ∈ R, 0 < r := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl|h
    · positivity
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact pos i hi
  let m := R.min' ⟨_,mem⟩
  have hm : 0 < m := p m (Finset.min'_mem R _)
  have b : m ≤ x/(F.card+1) := Finset.min'_le _ _ mem
  refine ⟨m/4,by positivity,?_,?_⟩
  · intro J hJ
    have u : m ≤ J.len := Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hJ))
    linarith
  · nlinarith [(le_div_iff₀ (by positivity : 0 < (F.card:ℝ)+1)).mp b,
      show 0 ≤ (F.card:ℝ)*m by positivity]

/-- All choices precede H. K bounds the physical labels. S = K+k+5
also covers the translated labels in the return and forward terms. -/
structure Plan (α : ℝ) (k : ℕ) where
  G : Guards α
  K : ℕ
  large : 3 < K*G.s
  h : ℝ
  hp : 0 < h
  F : Finset Seg
  split : splitOn F id
  d : ℝ
  dp : 0 < d
  trim : ∀ J ∈ F, 2*d < J.len
  branch : ∀ J ∈ F, J.fits G.s G.t ∨ J.fits G.r G.u
  narrow : ∀ J ∈ F, ((↑(K+k+5:ℕ):ℝ)+1)*J.len < α*(h/4)

namespace Plan
variable {α : ℝ} {k : ℕ} (P : Plan α k)

def S := P.K+k+5
def width := ∑ J ∈ P.F, (J.trim P.d).len

def cost := 2 * (loss P.S P.h + 2*(1-P.width))

/-- Sum of lengths of the two initial closed frequency intervals. -/
def span := (P.G.t-P.G.s) + (P.G.u-P.G.r)

/-- The three allowances in A.1. Both windows together have weight four
per unit of frequency. The time allowance counts each window once.
The strict width gap lets the columns fit for all sufficiently large H. -/
structure Good (η : ℝ) : Prop where
  positive : 0 < P.width
  gap : P.width < 1
  ends : 4*(1-P.span) < η/3
  bands : 4*(P.span-P.width) < η/3
  time : 2*loss P.S P.h < η/3

theorem total {η : ℝ} (good : P.Good η) : P.cost < η := by
  unfold cost
  linarith [good.ends,good.bands,good.time]

/-- The frequency lower bound s is also a lower bound on q. -/
theorem label_margin : 3/P.G.s + k + 4 < P.S := by
  have b := (div_lt_iff₀ P.G.active.lo).mpr P.large
  unfold S
  push_cast
  linarith

end Plan

theorem plan_exists {α η : ℝ} (ha : 0 < α) (ha' : α < 1) (k : ℕ) (he : 0 < η) :
    ∃ P : Plan α k, P.Good η := by
  obtain ⟨x,hx,hb⟩ := exists_between (show 0 < min (min (α/2) ((1-α)/2)) (min (1/8) (η/64))
    by positivity)
  rw [lt_min_iff,lt_min_iff,lt_min_iff] at hb
  obtain ⟨⟨x₁,x₂⟩,x₃,x₄⟩ := hb
  let G : Guards α := ⟨x,α-x,α+x,1-x,⟨ha,hx,by linarith⟩,by linarith,by linarith,
    by linarith,by linarith⟩
  obtain ⟨K,hk⟩ := exists_nat_gt (3/x)
  let S := K+k+5
  have pb : 0 < budget S := by unfold budget; positivity
  obtain ⟨h,hh,hl⟩ := exists_between (show 0 < x / ((2*(S:ℝ)+1)*budget S*2) by positivity)
  have small : loss S h < x := by
    unfold loss
    linarith [(lt_div_iff₀ (by positivity : 0 < (2*(S:ℝ)+1)*budget S*2)).mp hl]
  obtain ⟨F,c,s,w⟩ := both_mesh (a := x) (b := α-x) (c := α+x) (d := 1-x)
    (by linarith) (by linarith) (by linarith)
    (show 0 < α*(h/4)/((S:ℝ)+1) by positivity)
  obtain ⟨d,hd,t,b⟩ := trim_choice F hx fun J hJ =>
    (c J hJ).1.elim Seg.length Seg.length
  let P : Plan α k := ⟨G,K,(div_lt_iff₀ hx).mp hk,h,hh,F,s,d,hd,t,
    fun J hJ => (c J hJ).1,fun J hJ => by
      rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp (c J hJ).2⟩
  have width : P.width = 1-4*x-(F.card:ℝ)*(2*d) := by
    change ∑ J ∈ F, (J.trim d).len = _
    simp only [Seg.trim_len,Finset.sum_sub_distrib,w,Finset.sum_const,nsmul_eq_mul]
    ring
  have nn : 0 ≤ (F.card:ℝ)*(2*d) := by positivity
  have span : P.span = 1-4*x := by
    change ((α-x)-x) + ((1-x)-(α+x)) = _
    ring
  refine ⟨P,?_,?_,?_,?_,?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · change 2*loss S h < η/3
    linarith

end Rect
end Chirp
#print axioms Chirp.Rect.mesh
#print axioms Chirp.Rect.Plan.total
#print axioms Chirp.Rect.Plan.label_margin
#print axioms Chirp.Rect.plan_exists
