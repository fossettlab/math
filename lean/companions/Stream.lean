import Direct

namespace Dilation
noncomputable section
open Finset Module
abbrev Block (d : ℕ) := EuclideanSpace ℂ (Fin d)
variable {S : Type} {d : ℕ} [NeZero d]

def unpack (w : ℕ → Block d) (i : ℕ) := w (i/d) ⟨i%d, Nat.mod_lt _ (NeZero.pos d)⟩

theorem unpack_index (w : ℕ → Block d) (k : ℕ) (r : Fin d) :
    unpack w (d*k+r.val) = w k r := by
  simp [unpack, Nat.mul_add_div (NeZero.pos d), Nat.div_eq_of_lt r.isLt,
    Nat.mod_eq_of_lt r.isLt]

def localRun (step : ℕ → S → ℂ → S) (k : ℕ) (s : S) (x : Block d) (r : ℕ) :=
  run (fun i => step (d*k+i)) s (fun i => if h : i < d then x ⟨i,h⟩ else 0) r

def jump (d : ℕ) (step : ℕ → S → ℂ → S) (k : ℕ) (s : S) (x : Block d) :=
  localRun step k s x d

def readBlock (d : ℕ) (step : ℕ → S → ℂ → S) (out : ℕ → S → ℂ → ℂ)
    (k : ℕ) (s : S) (x : Block d) : Block d :=
  WithLp.toLp 2 (fun r => out (d*k+r.val) (localRun step k s x r.val) (x r))

theorem joinRun (step : ℕ → S → ℂ → S) (s : S) (w : ℕ → Block d)
    (k r : ℕ) (hr : r ≤ d) :
    localRun step k (run step s (unpack w) (d*k)) (w k) r =
      run step s (unpack w) (d*k+r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    unfold localRun at *
    rw [run, ← Nat.add_assoc, run, ih (by omega)]
    simp only [dif_pos (by omega : r < d), unpack_index w k ⟨r,by omega⟩]

theorem boundary (step : ℕ → S → ℂ → S) (s : S) (w : ℕ → Block d) (k : ℕ) :
    run (jump d step) s w k = run step s (unpack w) (d*k) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [run, ih, Nat.mul_succ]
    exact joinRun step s w k d le_rfl

def Accurate (d L : ℕ) (h : ℕ → ℂ) (τ : ℝ)
    (step : ℕ → S → ℂ → S) (s : S) (out : ℕ → S → ℂ → ℂ) : Prop :=
  ∀ (N M : ℕ) (x : ℕ → ℂ), N+d*L ≤ M → 0 < M →
    ∑ t ∈ range M, ‖sample d N L h x t - out t (run step s (input N x) t) (input N x t)‖^2 ≤
      τ^2 * ∑ i ∈ range N, ‖x i‖^2

theorem groupSum (d n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (d*n), f i = ∑ t ∈ range n, ∑ i : Fin d, f (d*t+i.val) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ,
      Fin.sum_univ_eq_sum_range (fun i => f (d*n+i))]

theorem prefix_run (step : ℕ → S → ℂ → S) (s : S) (x : ℕ → ℂ) (N t : ℕ)
    (le : t ≤ N) : run step s (input N x) t = run step s x t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, run, ih (by omega), input, if_pos (by omega)]

theorem interior (w : ℕ → Block d) (n L : ℕ) (h : ℕ → ℂ)
    (t : ℕ) (ht : t ∈ Icc L n) (r : Fin d) :
    sample d (d*(n+1)) L h (unpack w) (d*t+r.val) = filtered h L w t r := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp ht
  unfold sample filtered
  let P : Block d →ₗ[ℂ] ℂ := PiLp.projₗ 2 (β := fun _ : Fin d => ℂ) r
  change _ = P (∑ k ∈ range (L+1), h k • w (t-k))
  rw [map_sum]
  refine sum_congr rfl fun k hk => ?_
  have kle : k ≤ t := by have := mem_range.mp hk; omega
  have mem : d*(t-k)+r.val < d*(n+1) := by
    have := Nat.mul_le_mul_left d (show t-k ≤ n by omega)
    rw [Nat.mul_succ]; omega
  have eq : d*t+r.val = d*(t-k)+r.val+d*k := by
    rw [Nat.add_right_comm, ← Nat.left_distrib, Nat.sub_add_cancel kle]
  rw [sum_eq_single_of_mem (d*(t-k)+r.val) (mem_range.mpr mem)]
  · rw [if_pos eq, unpack_index]; rfl
  intro i _ ne
  exact if_neg (by omega)

theorem toBlocks (L : ℕ) (h : ℕ → ℂ) (τ : ℝ)
    (step : ℕ → S → ℂ → S) (s : S) (out : ℕ → S → ℂ → ℂ)
    (ok : Accurate d L h τ step s out) :
    Within (jump d step) s (readBlock d step out) h L τ := by
  intro n _ w hw
  let N := d*(n+1)
  let x := unpack w
  let f := fun i => ‖sample d N L h x i - out i (run step s (input N x) i) (input N x i)‖^2
  have e : ∑ i ∈ range N, ‖x i‖^2 = (n+1:ℝ) := by
    rw [groupSum]
    calc
      _ = ∑ _i ∈ range (n+1), (1:ℝ) := by
        refine sum_congr rfl fun i hi => ?_
        simp only [x, unpack_index, ← EuclideanSpace.norm_sq_eq, hw i
          (Nat.le_of_lt_succ (mem_range.mp hi)), one_pow]
      _ = _ := by simp
  have a := ok N (N+d*L) x le_rfl (by unfold N; have := NeZero.pos d; positivity)
  rw [e, mul_comm (τ^2)] at a
  have pos : ∀ i, 0 ≤ f i := fun _ => sq_nonneg _
  have b : ∑ i ∈ range N, f i ≤ (n+1:ℝ)*τ^2 :=
    (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_right N (d*L)))
      (fun i _ _ => pos i)).trans a
  rw [groupSum] at b
  refine le_trans (le_of_eq ?_) ((sum_le_sum_of_subset_of_nonneg
    (show Icc L n ⊆ range (n+1) from fun t ht => mem_range.mpr
      (Nat.lt_succ_of_le (mem_Icc.mp ht).2)) (fun _ _ _ => sum_nonneg (fun _ _ => pos _))).trans b)
  refine sum_congr rfl fun t ht => ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun r _ => ?_
  have l : d*t+r.val < N := by
    have := Nat.mul_le_mul_left d (mem_Icc.mp ht).2
    unfold N; rw [Nat.mul_succ]; omega
  unfold f x
  rw [interior w n L h t ht r, prefix_run _ _ _ _ _ l.le, input, if_pos l, unpack_index,
    boundary]
  simp only [PiLp.sub_apply, readBlock]
  rw [joinRun _ _ _ _ _ r.isLt.le]

variable [NormedAddCommGroup S] [NormedSpace ℂ S]

/-- Continuity is required on the composite prefix map only. -/
def Prefix (step : ℕ → S → ℂ → S) (s : S) :=
  ∀ k : ℕ, Continuous (fun x : Fin k → ℂ =>
    run step s (fun i => if hi : i < k then x ⟨i,hi⟩ else 0) k)

omit [NormedSpace ℂ S] in
theorem repeated (step : ℕ → S → ℂ → S) (s : S) (hc : Prefix step s) (t : ℕ) :
    Continuous (fun x : Block d => run (jump d step) s (fun _ => x) t) := by
  let f := fun x : Block d => fun i : Fin (d*t) => x ⟨i.val%d,Nat.mod_lt _ (NeZero.pos d)⟩
  have cf : Continuous f := continuous_pi fun i =>
    PiLp.continuous_apply 2 (fun _ : Fin d => ℂ) _
  refine ((hc (d*t)).comp cf).congr ?_
  intro x
  rw [boundary, ← prefix_run step s _ (d*t) (d*t) le_rfl]
  rfl

theorem sample_growth (h : ℕ → ℂ) (L : ℕ) (R τ : ℝ) (ht : 0 ≤ τ)
    (strict : τ < R) (radius : RadiusLower h L R) :
    ∃ K : ℕ, 0 < K ∧ ∀ (d : ℕ) [NeZero d] (S : Type) [NormedAddCommGroup S]
      [NormedSpace ℂ S], Cyclic (Block d) S →
      ∀ (step : ℕ → S → ℂ → S) (s : S) (out : ℕ → S → ℂ → ℂ),
      Prefix step s → Accurate d L h τ step s out → d ≤ K * finrank ℂ S := by
  obtain ⟨K,hk,growth⟩ := continuous_growth h L R τ ht strict radius
  refine ⟨K,hk,?_⟩
  intro d _ S _ _ top step s out hc ok
  have a := growth (Block d) S top _ _ _ (repeated step s hc) (toBlocks L h τ step s out ok)
  simpa [Block] using a

omit [NeZero d] in
/-- One full block induces a linear state update, even for a clocked system. -/
theorem jump_linear (T : ℕ → (S × ℂ) →ₗ[ℂ] S) (k : ℕ) :
    ∃ J : (S × Block d) →ₗ[ℂ] S, ∀ s x,
      J (s,x) = jump d (fun i a b => T i (a,b)) k s x := by
  let step := fun i a b => T i (a,b)
  have lin : ∀ r ≤ d, ∃ E : (S × Block d) →ₗ[ℂ] S,
      ∀ s x, E (s,x) = localRun step k s x r := by
    intro r hr
    induction r with
    | zero => exact ⟨LinearMap.fst _ _ _,fun _ _ => rfl⟩
    | succ r ih =>
      obtain ⟨E,he⟩ := ih (by omega)
      let P : Block d →ₗ[ℂ] ℂ := PiLp.projₗ 2 (β := fun _ : Fin d => ℂ) ⟨r,hr⟩
      refine ⟨(T (d*k+r)).comp (E.prod (P.comp (LinearMap.snd _ _ _))),?_⟩
      intro s x
      change T (d*k+r) (E (s,x),P x) = _
      rw [he]
      unfold localRun
      rw [run, dif_pos (show r < d from hr)]
      rfl
  exact lin d le_rfl

variable [FiniteDimensional ℂ S]

theorem stationary_lower (h : ℕ → ℂ) (L : ℕ) (R τ : ℝ) (ht : 0 ≤ τ)
    (strict : τ < R) (radius : RadiusLower h L R)
    (T : (S × ℂ) →ₗ[ℂ] S) (out : ℕ → S → ℂ → ℂ)
    (ok : Accurate d L h τ (fun _ a b => T (a,b)) 0 out) :
    d ≤ finrank ℂ S := by
  let step := fun (_ : ℕ) (a : S) (b : ℂ) => T (a,b)
  obtain ⟨p,n,hp,hl,gap⟩ := margin h L R τ ht strict radius
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have gain := toBlocks L h τ step 0 out ok n hl
  suffices finrank ℂ (Block d) ≤ finrank ℂ S by simpa [Block] using this
  refine block_lower (jump d step) 0 (readBlock d step out) (grid p)
    (unit_grid p) h L n hl _ ?_ _ gap gain
  intro lt
  obtain ⟨J,hJ⟩ := jump_linear (d := d) (fun _ => T) 0
  let E : Block d →ₗ[ℂ] S := J.comp (LinearMap.inr ℂ S (Block d))
  obtain ⟨u,hu,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := E) lt)
  let x := (‖u‖ : ℂ)⁻¹ • u
  have he : E x = 0 := by
    unfold x
    rw [map_smul, show E u = 0 from hu, smul_zero]
  have reset (a : ℂ) (i : ℕ) : run (jump d step) 0 (fun _ => a • x) i = 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [run,ih]
      change jump d step 0 0 (a • x) = 0
      rw [← hJ]
      change E (a • x) = 0
      rw [map_smul,he,smul_zero]
  exact ⟨x,norm_smul_inv_norm (𝕜 := ℂ) hne, fun i a =>
    (reset (grid p a) (i.val+1)).trans (reset (grid p 1) _).symm⟩

theorem clocked_growth (h : ℕ → ℂ) (L : ℕ) (R τ : ℝ) (ht : 0 ≤ τ)
    (strict : τ < R) (radius : RadiusLower h L R) :
    ∃ K : ℕ, 0 < K ∧ ∀ (d : ℕ) [NeZero d] (S : Type) [NormedAddCommGroup S]
      [NormedSpace ℂ S] [FiniteDimensional ℂ S],
      ∀ (T : ℕ → (S × ℂ) →ₗ[ℂ] S) (out : ℕ → S → ℂ → ℂ),
      Accurate d L h τ (fun i a b => T i (a,b)) 0 out → d ≤ K * finrank ℂ S := by
  obtain ⟨K,hk,growth⟩ := linear_growth h L R τ ht strict radius
  refine ⟨K,hk,?_⟩
  intro d _ S _ _ _ T out ok
  choose J eq using jump_linear (d := d) T
  have same : (fun i a b => J i (a,b)) = jump d (fun i a b => T i (a,b)) :=
    funext fun i => funext fun a => funext fun b => eq i a b
  have gain := toBlocks L h τ _ _ _ ok
  rw [← same] at gain
  simpa [Block] using growth (Block d) S J _ gain

#print axioms clocked_growth
#print axioms stationary_lower
#print axioms sample_growth
#print axioms toBlocks
end
end Dilation
