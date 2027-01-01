import TimeGuards

open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Rect
open Expansion
open scoped Classical

variable {w q v h y : ℝ} {S : ℕ} {I : Seg}

theorem stable_labels (hw : edge w) (hh : 0 < h)
    (hq : 0 < q) (hq' : q ≤ 1) (hk : 2 < S*q)
    (hv : 0 < v) (hv' : v ≤ 1) (hl : 2 < S*v)
    (d : |v-q| < h) (e : ∀ a ∈ Finset.Icc (-(S:ℤ)) S, |(a:ℝ)*(v-q)| < h)
    (hi : I ∈ times q S h) (hy : y ∈ (I.trim h).pts) :
    labels w v y = labels w q I.mid := by
  have ym := Seg.inside (time_fits hi hh) (time_mid hi hh)
  have s := time_margins hi hy
  have yv : y ∈ Ico 0 v := ⟨hh.le.trans s.1,by linarith [(abs_lt.mp d).1,s.2]⟩
  ext a
  by_cases ha : a ∈ Finset.Icc (-(S:ℤ)) S
  · have t : |(y+a*v)-(y+a*q)| < h := by rw [add_sub_add_left_eq_sub,← mul_sub]; exact e a ha
    rw [mem_labels hv]
    exact window_test hi hh hq ha hw hy t
  exact iff_of_false (fun f => ha (Finset.mem_Icc.mpr (label_bound hw hv hv' yv hl f)))
    (fun f => ha (Finset.mem_Icc.mpr (label_bound hw hq hq' ym hk f)))

def timeMass (w q : ℝ) (S : ℕ) (h : ℝ) :=
  ∑ I ∈ times q S h, (I.trim h).len * weight w q I.mid

def loss (S : ℕ) (h : ℝ) := (2*(S:ℝ)+1) * (budget S * (2*h))

/-- Bound the *weighted* deficit at the center speed. Stability then
transfers this retained mass to every frequency in the rectangle. -/
theorem time_mass (hw : edge w) (hh : 0 < h)
    (hq : 0 < q) (hq' : q ≤ 1) (hk : 2 < S*q) :
    2-loss S h ≤ timeMass w q S h ∧ timeMass w q S h ≤ 2 := by
  let T := times q S h
  let V := fun I : Seg => I.trim h
  let f := fun I : Seg => weight w q I.mid
  let M := 2*(S:ℝ)+1
  let P := paint T V f
  let U := paint T V (fun _ => 1)
  have fits : ∀ I ∈ T, (V I).fits 0 q := fun _ h => time_fits h hh
  obtain ⟨gi,ge⟩ := window_mass hw hq hq'
  obtain ⟨pi,pe⟩ := paint_integral fits f
  obtain ⟨ui,ue⟩ := paint_integral fits (fun _ => 1)
  have bound (y : ℝ) (hy : y ∈ Ico 0 q) :
      P y ≤ weight w q y ∧ weight w q y - P y ≤ M * (1-U y) := by
    by_cases h : ∃ i ∈ T, y ∈ (V i).pts
    · obtain ⟨i,hi,hy⟩ := h
      have e := stable_labels hw hh hq hq' hk hq hq' hk (by simpa) (by intros; simpa) hi hy
      have z : weight w q y = f i := congrArg (fun s : Finset ℤ => (s.card:ℝ)) e
      unfold P U
      rw [paint_on (time_split q S hh) hi hy,paint_on (time_split q S hh) hi hy,z]
      simp
    · push Not at h
      unfold P U
      rw [paint_off h,paint_off h,sub_zero,sub_zero,mul_one]
      exact ⟨Nat.cast_nonneg _,weight_le hw hq hq' hy hk⟩
  have cp : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ico 0 q) := const_int _ _ _
  have l := setIntegral_mono_on (gi.sub pi)
    ((cp.sub ui).const_mul M) measurableSet_Ico (fun x hx => (bound x hx).2)
  have r := setIntegral_mono_on pi gi measurableSet_Ico (fun x hx => (bound x hx).1)
  rw [pe,ge] at r
  change (∫ x in Ico 0 q, weight w q x - paint T V f x) ≤
    ∫ x in Ico 0 q, M * (1 - paint T V (fun _ => 1) x) at l
  rw [integral_sub gi pi,ge,pe,integral_const_mul,integral_sub cp ui,
    setIntegral_const,Real.volume_real_Ico,sub_zero,max_eq_left hq.le,smul_eq_mul,mul_one,ue] at l
  simp only [mul_one] at l
  have u : 2-timeMass w q S h ≤ loss S h :=
    l.trans (mul_le_mul_of_nonneg_left (time_loss hq S hh) (by unfold M; positivity))
  exact ⟨by linarith,r⟩

end Rect
end Chirp
#print axioms Chirp.Rect.stable_labels
#print axioms Chirp.Rect.time_mass
