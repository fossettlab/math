import EditBounds

open MeasureTheory Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Rect
open Expansion

variable (α w : ℝ) {H : ℕ}

/-- The physical input and output windows have left endpoints 0 and -H.
The unitary coordinate factors undo the lag modulation of the chirp. -/
def offset (w : ℝ) (H : ℕ) : ℤ := if w = 0 then 0 else -H
def rows (w : ℝ) (H : ℕ) := Ico (offset w H) (offset w H + 2*H)
def site (w : ℝ) (i : Fin (2*H)) : ℤ := offset w H + i.val

def phaseAt (α w : ℝ) (i : Fin (2*H)) : ℂ :=
  if w = 0 then (Expansion.tone α ^ i.val)⁻¹
  else modulation α H (i.rev.val+1)

lemma sites_iff (n : ℤ) : n ∈ rows w H ↔ ∃ i : Fin (2*H), n = site w i := by
  simp only [rows,mem_Ico,site]
  exact ⟨fun h => ⟨⟨(n-offset w H).toNat,by omega⟩,by simp; omega⟩,
    fun ⟨i,e⟩ => by omega⟩

lemma unit_phase (i : Fin (2*H)) : ‖phaseAt α w i‖ = 1 := by
  unfold phaseAt
  split
  · simp [Expansion.tone,osc_norm]
  · exact modulation_unit _ _ _

lemma phase_star (i : Fin (2*H)) :
    starRingEnd ℂ (phaseAt α w i) = (phaseAt α w i)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,unit_phase]
  simp

def inject (H : ℕ) : Window H →ₗ[ℂ] Lattice where
  toFun x := ∑ i : Fin (2*H), (phaseAt α w i * x i) • impulse (site w i)
  map_add' x y := by simp [mul_add,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum,mul_smul,mul_left_comm]

def crop (H : ℕ) : Lattice →ₗ[ℂ] Window H where
  toFun y := WithLp.toLp 2 fun i => (phaseAt α w i)⁻¹ * y (site w i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_left_comm]

lemma inject_apply (x : Window H) (n : ℤ) :
    inject α w H x n = ∑ i : Fin (2*H), if n = site w i then phaseAt α w i * x i else 0 := by
  change (∑ i : Fin (2*H), (phaseAt α w i * x i) • impulse (site w i)) n = _
  simp only [lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,impulse,
    lp.single_apply,Pi.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]

lemma inject_site (x : Window H) (i : Fin (2*H)) :
    inject α w H x (site w i) = phaseAt α w i * x i := by
  rw [inject_apply]
  simp [site,Fin.val_inj]

lemma crop_apply (y : Lattice) (i : Fin (2*H)) :
    crop α w H y i = (phaseAt α w i)⁻¹ * y (site w i) := rfl

lemma crop_inject (x : Window H) : crop α w H (inject α w H x) = x := by
  ext i
  rw [crop_apply,inject_site,inv_mul_cancel_left₀]
  exact norm_ne_zero_iff.mp (by rw [unit_phase]; exact one_ne_zero)

theorem inject_crop (y : Lattice) :
    inject α w H (crop α w H y) = timeMask (rows w H) y := by
  apply lp.ext
  funext n
  change _ = (rows w H).indicator y n
  by_cases m : n ∈ rows w H
  · rw [indicator_of_mem m]
    obtain ⟨i,rfl⟩ := (sites_iff w n).mp m
    rw [inject_site,crop_apply,mul_inv_cancel_left₀]
    exact norm_ne_zero_iff.mp (by rw [unit_phase]; exact one_ne_zero)
  rw [indicator_of_notMem m,inject_apply]
  exact Finset.sum_eq_zero fun i _ => if_neg (fun h => m ((sites_iff w n).mpr ⟨i,h⟩))

theorem inner_crop (x : Window H) (y : Lattice) :
    ⟪inject α w H x,y⟫_ℂ = ⟪x,crop α w H y⟫_ℂ := by
  change ⟪∑ i : Fin (2*H), (phaseAt α w i * x i) • impulse (site w i),y⟫_ℂ = _
  rw [sum_inner,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_left,impulse,lp.inner_single_left,RCLike.inner_apply,RCLike.inner_apply,
    map_mul,phase_star,crop_apply,map_one]
  ring

theorem inject_norm (x : Window H) : ‖inject α w H x‖ = ‖x‖ := by
  have e := inner_crop α w x (inject α w H x)
  rw [crop_inject] at e
  have h := congrArg norm e
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,norm_pow,norm_pow,
    RCLike.norm_ofReal,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (norm_nonneg _)] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem crop_norm (H : ℕ) (y : Lattice) : ‖crop α w H y‖ ≤ ‖y‖ := by
  rw [← inject_norm α w,inject_crop]
  exact mask_norm _ _

lemma cropped_inner (H : ℕ) (x y : Lattice) :
    ⟪crop α w H x,crop α w H y⟫_ℂ = ⟪x,timeMask (rows w H) y⟫_ℂ := by
  apply (starRingEnd ℂ).injective
  rw [inner_conj_symm,inner_conj_symm,← inner_crop,inject_crop]

end Rect
end Chirp
#print axioms Chirp.Rect.inject_crop
#print axioms Chirp.Rect.inner_crop
#print axioms Chirp.Rect.inject_norm
#print axioms Chirp.Rect.crop_norm
