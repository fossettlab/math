import Decay
import FourierRows
open Module Finset AddChar ZMod
open scoped InnerProductSpace
noncomputable section
namespace Chirp
abbrev Lattice := lp (fun _ : ℤ => ℂ) 2
variable {N : ℕ} [NeZero N]

def carrier (a l : ℤ) (j : ZMod N) : Lattice :=
  ∑ n ∈ Ico a (a+N), lp.single 2 (n+l) (tone j (n : ZMod N))

lemma carrier_at (a l : ℤ) (j : ZMod N) (n : ℤ) :
    carrier a l j n = packet a j (n-l) := by
  simp only [carrier,lp.coeFn_sum,Finset.sum_apply,lp.single_apply, Pi.single_apply]
  simp [show ∀ i : ℤ, n = i+l ↔ n-l = i by intro i; omega, packet]

lemma cycle_sum (a : ℤ) (f : ZMod N → ℂ) :
    ∑ n ∈ Ico a (a+N), f (n : ZMod N) = ∑ i, f i := by
  apply Finset.sum_bij (fun (n : ℤ) _ => (n : ZMod N))
  · simp
  · intro i hi k hk e
    rw [mem_Ico] at hi hk
    have h := ((ZMod.intCast_eq_intCast_iff _ _ _).mp e).sub_right a
    unfold Int.ModEq at h
    rwa [Int.emod_eq_of_lt (by omega : 0 ≤ i-a) (by omega),
      Int.emod_eq_of_lt (by omega : 0 ≤ k-a) (by omega), sub_left_inj] at h
  · intro i _
    refine ⟨a+(i-a).val,mem_Ico.mpr ⟨by omega,by have := (i-a).val_lt; omega⟩,?_⟩
    simp
  · intros; rfl

theorem carriers (a l : ℤ) : Orthonormal ℂ (carrier (N := N) a l) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [← orthonormal_iff_ite.mp tones i j, PiLp.inner_apply, ← cycle_sum a]
  unfold carrier at *
  rw [sum_inner]
  apply sum_congr rfl
  intro n hn
  rw [lp.inner_single_left]
  change ⟪tone i (n : ZMod N), carrier a l j (n+l)⟫_ℂ = _
  rw [carrier_at,add_sub_cancel_right,packet,if_pos (mem_Ico.mp hn)]

abbrev Amplitudes (J : Finset (ZMod N)) := EuclideanSpace ℂ J

def synth (a l : ℤ) {J : Finset (ZMod N)} (x : Amplitudes J) :=
  ∑ j : J, x j • carrier a l j.val

theorem synth_norm (a l : ℤ) {J : Finset (ZMod N)} (x : Amplitudes J) :
    ‖synth a l x‖ = ‖x‖ := by
  have h := ((carriers (N := N) a l).comp (fun j : J => j.val)
    Subtype.val_injective).inner_sum x.ofLp x.ofLp univ
  have eq : ⟪synth a l x,synth a l x⟫_ℂ = ⟪x,x⟫_ℂ := by
    rw [PiLp.inner_apply]
    simpa only [RCLike.inner_apply, mul_comm, Function.comp_apply, synth] using h
  have he : ‖synth a l x‖^2 = ‖x‖^2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), eq]
  nlinarith [norm_nonneg (synth a l x),norm_nonneg x]

def rotate (l : ℤ) {J : Finset (ZMod N)} (x : Amplitudes J) : Amplitudes J :=
  WithLp.toLp 2 fun j => stdAddChar (j.val * (-l : ZMod N)) * x j

lemma rotate_norm (l : ℤ) {J : Finset (ZMod N)} (x : Amplitudes J) :
    ‖rotate l x‖ = ‖x‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  simp [rotate,stdAddChar_apply]

variable {J : Finset (ZMod N)}

def shiftError (a l : ℤ) (x : Amplitudes J) :=
  synth a l x - synth a 0 (rotate l x)

lemma shift_bound (a l : ℤ) (x : Amplitudes J) :
    ‖shiftError a l x‖ ≤ 2*‖x‖ := by
  apply (norm_sub_le _ _).trans
  rw [synth_norm,synth_norm,rotate_norm,two_mul]

lemma central_rows (a : ℤ) (K : ℕ) (b : ℤ → ℂ) (x : Amplitudes J) (n : ℤ) :
    (∑ l ∈ Icc (-(K:ℤ)) (K:ℤ), b l • shiftError a l x) n =
      edits a K b J x.ofLp n := by
  simp only [shiftError,synth,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,
    Pi.smul_apply,lp.coeFn_sub,Pi.sub_apply,smul_eq_mul,carrier_at,
    rotate, WithLp.ofLp_toLp, edits,LinearMap.coe_mk,AddHom.coe_mk,defectAt,symbolAt]
  simp_rw [← sum_sub_distrib,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_mul, ← sum_sub_distrib, Finset.mul_sum]
  apply sum_congr rfl
  intros
  rw [show n - (0:ℤ) = n by omega]
  ring

def convPacket (a : ℤ) (b : ℤ → ℂ) (x : Amplitudes J) :=
  ∑' l, b l • synth a l x

def diagPacket (a : ℤ) (b : ℤ → ℂ) (x : Amplitudes J) :=
  ∑' l, b l • synth a 0 (rotate l x)

lemma sum_packet (a : ℤ) {b : ℤ → ℂ} (hb : Summable fun l => ‖b l‖)
    (x : Amplitudes J) :
    Summable (fun l => b l • synth a l x) ∧
    Summable (fun l => b l • synth a 0 (rotate l x)) := by
  constructor <;> apply Summable.of_norm_bounded (hb.mul_right ‖x‖) <;>
    intro l <;> simp [norm_smul,synth_norm,rotate_norm]

lemma restore {K : ℕ} {b : ℤ → ℂ} (h : Summable fun l => ‖omitted K b l‖) :
    Summable fun l => ‖b l‖ := by
  let S := Icc (-(K:ℤ)) (K:ℤ)
  rw [← summable_subtype_and_compl (s := (S : Set ℤ))]
  refine ⟨(hasSum_fintype _).summable,(h.subtype (· ∈ (S : Set ℤ)ᶜ)).congr ?_⟩
  intro l
  exact congrArg norm (if_neg (show l.val ∉ S from l.property))

theorem packet_error (a : ℤ) (K : ℕ) (b : ℤ → ℂ)
    (h : Summable fun l => ‖omitted K b l‖) (x : Amplitudes J)
    (good : edits a K b J x.ofLp = 0) :
    ‖convPacket a b x - diagPacket a b x‖ ≤
      2 * (∑' l, ‖omitted K b l‖) * ‖x‖ := by
  obtain ⟨hs,ht⟩ := sum_packet a (restore h) x
  have cut : ∑ l ∈ Icc (-(K:ℤ)) (K:ℤ), b l • shiftError a l x = 0 := by
    apply lp.ext
    funext n
    rw [central_rows,good]; rfl
  have eq : convPacket a b x - diagPacket a b x =
      ∑' l, omitted K b l • shiftError a l x := by
    unfold convPacket diagPacket
    rw [← hs.tsum_sub ht]
    simp_rw [← smul_sub]
    have sm : Summable fun l => b l • shiftError a l x := by
      simpa only [shiftError,smul_sub] using hs.sub ht
    change (∑' l, b l • shiftError a l x) = _
    have sm' : Summable fun l => omitted K b l • shiftError a l x := by
      apply Summable.of_norm_bounded (h.mul_right (2*‖x‖))
      intro l; rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (shift_bound _ _ _) (norm_nonneg _)
    let T := Icc (-(K:ℤ)) (K:ℤ)
    rw [← sm.sum_add_tsum_compl (s := T), ← sm'.sum_add_tsum_compl (s := T)]
    have z : ∑ l ∈ T, omitted K b l • shiftError a l x = 0 :=
      sum_eq_zero fun l hl => by rw [omitted, if_pos hl,zero_smul]
    rw [z, show ∑ l ∈ T, b l • shiftError a l x = 0 from cut]
    congr 1
    apply tsum_congr
    intro l
    rw [omitted, if_neg (show l.val ∉ T from l.property)]
  rw [eq]
  have bd (l : ℤ) : ‖omitted K b l • shiftError a l x‖ ≤ ‖omitted K b l‖ * (2*‖x‖) := by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (shift_bound _ _ _) (norm_nonneg _)
  have sm := (h.mul_right (2*‖x‖)).of_nonneg_of_le (fun _ => norm_nonneg _) bd
  exact (norm_tsum_le_tsum_norm sm).trans ((sm.tsum_le_tsum bd (h.mul_right _)).trans
    (by rw [h.tsum_mul_right]; apply le_of_eq; ring))

def freq (j : ZMod N) : AddCircle (1:ℝ) := ((-(j.val:ℝ)/N : ℝ) : AddCircle (1:ℝ))

lemma eval_phase (j : ZMod N) (l : ℤ) :
    stdAddChar (j * (-l : ZMod N)) = fourier l (freq j) := by
  rw [show j * (-l : ZMod N) = ((j.val * -l : ℤ) : ZMod N) by simp,
    stdAddChar_coe, freq, fourier_coe_apply]
  push_cast
  congr 1
  ring

lemma coeff_eq (d : C(AddCircle (1:ℝ),ℂ)) :
    coeff (fun t : ℝ => d t) = fourierCoeff d := by
  funext l
  rw [coeff, fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral _ _ 0]
  simp

def sampleDiag (d : C(AddCircle (1:ℝ),ℂ)) (x : Amplitudes J) : Amplitudes J :=
  WithLp.toLp 2 (fun j => d (freq j.val) * x j)

theorem diagonal_eval (a : ℤ) (d : C(AddCircle (1:ℝ),ℂ))
    (hb : Summable (fun l => ‖fourierCoeff d l‖)) (x : Amplitudes J) :
    diagPacket a (fourierCoeff d) x = synth a 0 (sampleDiag d x) := by
  let q (j : J) (l : ℤ) := fourierCoeff d l * stdAddChar (j.val * (-l : ZMod N))
  have s (j : J) : HasSum (q j) (d (freq j.val)) := by
    simpa only [q,eval_phase,smul_eq_mul] using
      has_pointwise_sum_fourier_series_of_summable (f := d) hb.of_norm (freq j.val)
  let z (j : J) (l : ℤ) := (q j l * x j) • carrier a 0 j.val
  have hz (j : J) : HasSum (z j) ((d (freq j.val) * x j) • carrier a 0 j.val) :=
    ((s j).mul_right _).smul_const _
  have eq (l : ℤ) : fourierCoeff d l • synth a 0 (rotate l x) = ∑ j, z j l := by
    simp only [synth,rotate,WithLp.ofLp_toLp, Finset.smul_sum, smul_smul,z,q,mul_assoc]
  unfold diagPacket
  simp_rw [eq]
  rw [Summable.tsum_finsetSum (f := z) (fun j _ => (hz j).summable)]
  exact sum_congr rfl (fun j _ => (hz j).tsum_eq)

/-- The Fourier series convention here uses the reflected symbol d(v) =
paper_symbol(-v), so its coefficient at l multiplies the shift by l. -/
def allowance (K p : ℕ) (C : ℝ) := 2 * (4 * (2^(p+1)*C) / (K:ℝ)^p)

theorem smooth_factor (a : ℤ) (d : C(AddCircle (1:ℝ),ℂ))
    {p K : ℕ} (hp : 0 < p) (hk : 0 < K) {C : ℝ} (hc : 0 ≤ C)
    {f : ℕ → ℝ → ℂ} (jet : Jet (p+1) C f) (base : f 0 = fun t : ℝ => d t)
    (J : Finset (ZMod N)) :
    ∃ R : Amplitudes J →ₗ[ℂ] (ℤ → ℂ), finrank ℂ R.range ≤ 4*K ∧
      ∀ x, R x = 0 → ‖convPacket a (fourierCoeff d) x - synth a 0 (sampleDiag d x)‖ ≤
        allowance K p C * ‖x‖ := by
  let T := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : J => ℂ)).toLinearEquiv.toLinearMap
  refine ⟨(edits a K (fourierCoeff d) J).comp T, ?_, ?_⟩
  · exact (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans
      (edit_rank _ _ _ _)
  intro x hx
  have h := smooth_tail hp hk hc jet
  rw [base,coeff_eq] at h
  rw [← diagonal_eval a d (restore h.1)]
  exact (packet_error _ _ _ h.1 x hx).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.2 (by norm_num)) (norm_nonneg _))

theorem frequency_localization (a : ℤ) (d : C(AddCircle (1:ℝ),ℂ))
    {p K : ℕ} (hp : 0 < p) (hk : 0 < K) {C : ℝ} (hc : 0 ≤ C)
    {f : ℕ → ℝ → ℂ} (jet : Jet (p+1) C f) (base : f 0 = fun t : ℝ => d t)
    (J : Finset (ZMod N)) (one : ∀ j : J, d (freq j.val) = 1)
    (T : Lattice →ₗᵢ[ℂ] Lattice) :
    ∃ R : Amplitudes J →ₗ[ℂ] (ℤ → ℂ), finrank ℂ R.range ≤ 4*K ∧
      ∀ x, R x = 0 → ‖T (synth a 0 x) - T (convPacket a (fourierCoeff d) x)‖ ≤
        allowance K p C * ‖x‖ := by
  obtain ⟨R,r,h⟩ := smooth_factor a d hp hk hc jet base J
  refine ⟨R,r,fun x hx => ?_⟩
  have eq : sampleDiag d x = x := PiLp.ext fun i => by simp [sampleDiag,one i]
  rw [← map_sub,T.norm_map,norm_sub_rev]
  simpa only [eq] using h x hx

end Chirp
#print axioms Chirp.carriers
#print axioms Chirp.synth_norm
#print axioms Chirp.packet_error
#print axioms Chirp.diagonal_eval
#print axioms Chirp.smooth_factor
#print axioms Chirp.frequency_localization
