import Stream

namespace Dilation
open Finset Module
noncomputable section

abbrev Line (m : ℕ) := Fin m → ℂ

def tap (m k : ℕ) : (Line m × ℂ) →ₗ[ℂ] ℂ :=
  if k = 0 then LinearMap.snd _ _ _
  else if hk : k-1 < m then
    (LinearMap.proj ⟨k-1,hk⟩).comp (LinearMap.fst _ _ _)
  else 0

def shift (m : ℕ) : (Line m × ℂ) →ₗ[ℂ] Line m :=
  LinearMap.pi fun i : Fin m => tap m i.val

def readLine (d L : ℕ) (h : ℕ → ℂ) : (Line (d*L) × ℂ) →ₗ[ℂ] ℂ :=
  ∑ k ∈ range (L+1), h k • tap (d*L) (d*k)

theorem delay (m : ℕ) (x : ℕ → ℂ) (t k : ℕ) (hk : k ≤ m) :
    tap m k (run (fun _ a b => shift m (a,b)) 0 x t,x t) =
      if k ≤ t then x (t-k) else 0 := by
  induction t generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [tap,show k < m by omega, run]
  | succ t ih =>
    cases k with
    | zero => rfl
    | succ k =>
      unfold tap
      rw [if_neg (by omega), dif_pos (by omega)]
      change tap m k (run (fun _ a b => shift m (a,b)) 0 x t,x t) = _
      rw [ih _ (by omega)]
      simp

theorem exact_line (d N L : ℕ) (h x : ℕ → ℂ) (t : ℕ) :
    readLine d L h (run (fun _ a b => shift (d*L) (a,b)) 0 (input N x) t,input N x t)
      = sample d N L h x t := by
  unfold readLine sample
  rw [LinearMap.sum_apply]
  refine sum_congr rfl fun k hk => ?_
  rw [LinearMap.smul_apply, delay _ _ _ _ (Nat.mul_le_mul_left d
    (Nat.le_of_lt_succ (mem_range.mp hk)))]
  by_cases le : d*k ≤ t
  · rw [if_pos le]
    by_cases mem : t - d*k < N
    · rw [sum_eq_single_of_mem (t-d*k) (mem_range.mpr mem)]
      · rw [if_pos (by omega), input, if_pos mem, smul_eq_mul]
      intro i _ ne
      exact if_neg (by omega)
    · rw [input, if_neg mem, smul_zero]
      exact (sum_eq_zero fun i hi => if_neg (by have := mem_range.mp hi; omega)).symm
  · rw [if_neg le, smul_zero]
    exact (sum_eq_zero fun i _ => if_neg (by omega)).symm

def Fits (d L m : ℕ) (h : ℕ → ℂ) (τ : ℝ) : Prop :=
  ∃ (T : (Line m × ℂ) →ₗ[ℂ] Line m) (O : (Line m × ℂ) →ₗ[ℂ] ℂ),
    Accurate d L h τ (fun _ s x => T (s,x)) 0 (fun _ s x => O (s,x))

theorem fits_delay (d L : ℕ) (h : ℕ → ℂ) (τ : ℝ) : Fits d L (d*L) h τ := by
  refine ⟨shift _,readLine d L h,?_⟩
  intro N M x _ _
  simp only [exact_line, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sum_const_zero]
  positivity

theorem fits_center (d L : ℕ) (h : ℕ → ℂ) (τ : ℝ)
    (c : ℂ) (hi : ∀ w : ℂ, ‖w‖ = 1 → ‖curve h L w - c‖ ≤ τ) : Fits d L 0 h τ := by
  refine ⟨0,c • LinearMap.snd _ _ _,?_⟩
  intro N M x hm pos
  exact direct d N L M h x hm pos τ c hi

theorem stationary_bounds (d L : ℕ) [NeZero d] (h : ℕ → ℂ) (R τ : ℝ)
    (ht : 0 ≤ τ) (lo : RadiusLower h L R)
    (hi : ∃ c : ℂ, ∀ w : ℂ, ‖w‖ = 1 → ‖curve h L w - c‖ ≤ R) :
    (R ≤ τ → Fits d L 0 h τ) ∧ Fits d L (d*L) h τ ∧
      (τ < R → ∀ m, Fits d L m h τ → d ≤ m) := by
  refine ⟨?_,fits_delay d L h τ,?_⟩
  · intro le
    obtain ⟨c,hc⟩ := hi
    exact fits_center d L h τ c (fun w hw => (hc w hw).trans le)
  · rintro strict m ⟨T,O,ok⟩
    simpa [Line] using stationary_lower h L R τ ht strict lo T (fun _ a b => O (a,b)) ok

theorem enclosing (h : ℕ → ℂ) (L : ℕ) :
    ∃ R : ℝ, RadiusLower h L R ∧ ∃ c : ℂ, ∀ w : ℂ, ‖w‖ = 1 →
      ‖curve h L w - c‖ ≤ R := by
  let C := Metric.sphere (0:ℂ) 1
  have compact : IsCompact C := isCompact_sphere _ _
  have one : (1:ℂ) ∈ C := by simp [C]
  let f := fun c w : ℂ => ‖curve h L w - c‖
  let cost := fun c => sSup (f c '' C)
  have cont : Continuous cost := compact.continuous_sSup (f := f) (by
    change Continuous (fun p : ℂ × ℂ => f p.1 p.2)
    unfold f curve; fun_prop)
  have dom (c w : ℂ) (hw : w ∈ C) : f c w ≤ cost c := by
    have ht : Continuous (f c) := by unfold f curve; fun_prop
    exact le_csSup (compact.bddAbove_image ht.continuousOn) (Set.mem_image_of_mem _ hw)
  let a := curve h L 1
  have base : a ∈ Metric.closedBall a (cost a) :=
    Metric.mem_closedBall.mpr (by rw [dist_self]; exact (norm_nonneg _).trans (dom a 1 one))
  obtain ⟨b,_,best⟩ := (isCompact_closedBall a (cost a)).exists_isMinOn
    ⟨a,base⟩ cont.continuousOn
  refine ⟨cost b,?_,b,fun w hw => dom b w (by simp [C,hw])⟩
  intro c
  have min : cost b ≤ cost c := by
    by_cases hc : c ∈ Metric.closedBall a (cost a)
    · exact best hc
    · apply (best base).trans
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, not_le] at hc
      exact hc.le.trans (dom c 1 one)
  have ht : Continuous (f c) := by unfold f curve; fun_prop
  obtain ⟨w,hw,maxi⟩ := compact.exists_isMaxOn ⟨1,one⟩ ht.continuousOn
  refine ⟨w, by simpa [C,Metric.mem_sphere] using hw, min.trans ?_⟩
  apply csSup_le ⟨_,Set.mem_image_of_mem (f c) one⟩
  rintro _ ⟨z,hz,rfl⟩
  exact maxi hz

#print axioms enclosing
#print axioms exact_line
#print axioms stationary_bounds
end
end Dilation
