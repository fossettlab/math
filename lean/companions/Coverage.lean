import Rectangles

open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Rect
open Expansion
open scoped Classical

namespace Plan
variable {α η : ℝ} {k : ℕ} (P : Plan α k) {J I : Seg} {v y w : ℝ} {a : ℤ}

def kept (v y : ℝ) := ∃ r ∈ P.tiles, (v,y) ∈ P.box r

def dropped (w v y : ℝ) :=
  if P.kept v y then 0 else weight w (speedAt α v) y

def missing (w v : ℝ) := ∫ y in Ioo 0 (speedAt α v), P.dropped w v y

def mass (w : ℝ) := ∑ r ∈ P.tiles, P.area r * (indices α w r).card

def rowMass (w : ℝ) (J : Seg) := timeMass w (center α J) P.S P.h

theorem mass_rows (w : ℝ) :
    P.mass w = ∑ J ∈ P.F, (P.part J).len * P.rowMass w J := by
  rw [mass,tiles,Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro J _
  rw [rowMass,timeMass,Finset.mul_sum]
  simp only [area,indices,cells,base,weight,mul_assoc]

lemma row_kept (hj : J ∈ P.F) (hv : v ∈ (P.part J).pts) :
    P.kept v y ↔ ∃ I ∈ P.cells J, y ∈ (P.base I).pts := by
  constructor
  · rintro ⟨⟨j,i⟩,hr,e⟩
    obtain ⟨g,t⟩ := Finset.mem_sigma.mp hr
    have eq : j = J := by
      by_contra ne
      exact Set.disjoint_left.mp (P.disjoint_parts j g J hj ne).disjoint e.1 hv
    subst j
    exact ⟨i,t,e.2⟩
  · rintro ⟨i,hi,hy⟩
    exact ⟨⟨J,i⟩,Finset.mem_sigma.mpr ⟨hj,hi⟩,hv,hy⟩

lemma slice (hw : edge w) (hv : v ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (P.dropped w v) (Ico 0 (speedAt α v)) ∧
      P.missing w v = 2 - paint P.F P.part (P.rowMass w) v := by
  obtain ⟨q₁,q₂⟩ := speed_domain P.parameters.1 P.parameters.2.1 hv
  obtain ⟨gi,ge⟩ := window_mass hw (hv.1.trans_le q₁) q₂
  rw [missing,setIntegral_congr_set Ioo_ae_eq_Ico]
  by_cases ex : ∃ J ∈ P.F, v ∈ (P.part J).pts
  · obtain ⟨J,hj,hv⟩ := ex
    let f := fun I : Seg => weight w (center α J) I.mid
    have fits (I) (hi : I ∈ P.cells J) : (P.base I).fits 0 (speedAt α v) := by
      obtain ⟨l,m,_⟩ := time_fits hi P.hp
      have g := (mem_gaps.mp (Finset.mem_filter.mp hi).1).2.2.1.2.2
      have d := P.drift hj (P.part_mem hv)
      exact ⟨l,m,by simp only [base,Seg.trim]; linarith [(abs_lt.mp d).1]⟩
    obtain ⟨pi,pe⟩ := paint_integral fits f
    have eq : P.dropped w v = weight w (speedAt α v) - paint (P.cells J) P.base f := by
      funext y
      simp only [dropped,Pi.sub_apply]
      by_cases h : P.kept v y
      · obtain ⟨i,t,hy⟩ := (P.row_kept hj hv).mp h
        have b : weight w (speedAt α v) y = f i := congrArg
          (fun s : Finset ℤ => (s.card:ℝ)) ((P.stable hj t hv hy).2 w hw)
        have sep : splitOn (P.cells J) P.base := time_split _ _ P.hp
        rw [if_pos h,paint_on sep t hy,b,sub_self]
      rw [if_neg h,paint_off (fun i hi y => h ((P.row_kept hj hv).mpr ⟨i,hi,y⟩)),sub_zero]
    refine ⟨eq.symm ▸ gi.sub pi,?_⟩
    rw [eq]
    simp only [Pi.sub_apply]
    rw [integral_sub gi pi,ge,pe,paint_on P.disjoint_parts hj hv]
    rfl
  push Not at ex
  have eq : P.dropped w v = weight w (speedAt α v) := by
    funext y
    exact if_neg (fun ⟨r,hr,t⟩ => ex _ (P.tile_mem hr).1 t.1)
  rw [eq,paint_off ex,sub_zero]
  exact ⟨gi,ge⟩

theorem missing_integral (hw : edge w) :
    IntegrableOn (P.missing w) (Ioo 0 1) ∧ (∫ v in Ioo (0:ℝ) 1, P.missing w v) = 2-P.mass w := by
  obtain ⟨pi,pe⟩ := paint_integral (fun J hj => P.part_fits (J := J) hj) (P.rowMass w)
  have eq : EqOn (P.missing w) ((fun _ => 2) - paint P.F P.part (P.rowMass w)) (Ioo 0 1) :=
    fun _ hv => (P.slice hw hv).2
  have ci := const_int 0 1 2
  refine ⟨((ci.sub pi).mono_set Ioo_subset_Ico_self).congr_fun eq.symm measurableSet_Ioo,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo eq,setIntegral_congr_set Ioo_ae_eq_Ico]
  simp only [Pi.sub_apply]
  rw [integral_sub ci pi,pe,setIntegral_const,Real.volume_real_Ico,P.mass_rows]
  norm_num

/-- The loss vanishes with the guards, but is strictly positive at each
fixed choice. Both the input and output windows have spare capacity. -/
theorem deficit (good : P.Good η) (hw : edge w) :
    0 < 2-P.mass w ∧ 2-P.mass w ≤ loss P.S P.h + 2*(1-P.width) := by
  have bound (J) (hj : J ∈ P.F) := by
    obtain ⟨p,u,_,l⟩ := P.speed hj (P.mid hj)
    exact time_mass hw P.hp p u l
  have h : P.width * (2-loss P.S P.h) ≤ P.mass w ∧ P.mass w ≤ P.width * 2 := by
    rw [P.mass_rows,width,Finset.sum_mul,Finset.sum_mul]
    constructor
    · exact Finset.sum_le_sum fun J hj => mul_le_mul_of_nonneg_left
        (bound J hj).1 (Seg.length (P.part_fits hj)).le
    · exact Finset.sum_le_sum fun J hj => mul_le_mul_of_nonneg_left
        (bound J hj).2 (Seg.length (P.part_fits hj)).le
  have el : 0 ≤ loss P.S P.h := by
    have := P.hp
    unfold loss budget
    positivity
  exact ⟨by linarith [h.2,good.gap],by nlinarith [h.1,good.gap]⟩

/-- The paper's actual omitted integral, including the unbounded multiplicity
near zero. Both nested integrals use the original open domain. -/
def omitted :=
  ∫ v in Ioo (0:ℝ) 1, ∫ y in Ioo 0 (speedAt α v),
    if P.kept v y then 0 else weight 0 (speedAt α v) y + weight (-1) (speedAt α v) y

theorem omitted_eq : P.omitted = (2-P.mass 0) + (2-P.mass (-1)) := by
  have u : edge 0 := .inl rfl
  have t : edge (-1) := .inr rfl
  obtain ⟨ui,ue⟩ := P.missing_integral u
  obtain ⟨ti,te⟩ := P.missing_integral t
  rw [← ue,← te,← integral_add ui ti,omitted]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  have a := (P.slice u hv).1.mono_set Ioo_subset_Ico_self
  have b := (P.slice t hv).1.mono_set Ioo_subset_Ico_self
  change _ = P.missing 0 v + P.missing (-1) v
  rw [missing,missing,← integral_add a b]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y _
  by_cases h : P.kept v y <;> simp [dropped,h]

theorem coverage (good : P.Good η) : P.omitted < η := by
  rw [P.omitted_eq]
  have h := P.total good
  unfold cost at h
  linarith [(P.deficit good (.inl rfl : edge 0)).2,
    (P.deficit good (.inr rfl : edge (-1))).2]

end Plan

end Rect
end Chirp
#print axioms Chirp.Rect.Plan.mass_rows
#print axioms Chirp.Rect.Plan.missing_integral
#print axioms Chirp.Rect.Plan.deficit
#print axioms Chirp.Rect.Plan.omitted_eq
#print axioms Chirp.Rect.Plan.coverage
