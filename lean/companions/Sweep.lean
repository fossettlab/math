import Band
import Transport
open MeasureTheory AddCircle Set Module
open scoped InnerProductSpace ContDiff
noncomputable section
namespace Chirp
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

namespace SweepBand
variable {Φ : UnitCircle → ℝ} (D : SweepBand Φ)

lemma absolute : Summable fun l => ‖fourierCoeff D.d l‖ := by
  obtain ⟨C,hc,f,j,e⟩ := D.jet 2
  have s := smooth_tail (p := 1) (K := 1) (by decide) (by decide) hc j
  rw [e,coeff_eq] at s
  exact restore s.1

def angle (H : ℝ) (l : ℤ) (t x : ℝ) :=
  2*Real.pi*(t*x + H*l*D.phase x)

theorem entry (hm : Measurable Φ) (H : ℝ) (l s n : ℤ) :
    transport hm H l (column (fourierCoeff D.d) s) n =
    integralWave D.a D.b D.u (D.angle H l ((s:ℝ)-n)) := by
  apply band_kernel D.d D.absolute _ _ (transport_symbol hm H l) s n
    D.ha.le D.hab.le D.hb.le
  · intro x hx ho
    rw [D.realCut,(D.away x ⟨hx.1.le,hx.2⟩ (fun h => ho ⟨h.1,h.2.le⟩)).eq_of_nhds]
    simp
  · intro x hx
    rw [fourier_coe_apply,rotor,D.matchesPhase x (by
      rw [uIcc_of_le D.hab.le]; exact ⟨hx.1.le,hx.2⟩),D.realCut]
    unfold angle oscillation
    rw [← mul_assoc,← Complex.exp_add,mul_comm]
    congr 2
    push_cast
    ring

theorem uniform (hm : Measurable Φ) {l : ℤ} (hg : D.guarded l) (r : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ H : ℝ, 1 ≤ H → ∀ s n : ℤ,
      D.h*H/2 ≤ |(s:ℝ)-n-H*(-(l:ℝ)*D.q₀)| →
      ‖transport hm H l (column (fourierCoeff D.d) s) n‖ ≤
        B/(H+|((n-s:ℤ):ℝ)|)^r := by
  let ι := {p : ℝ × ℝ // 1 ≤ p.1 ∧ D.h*p.1/2 ≤ |p.2-p.1*(-(l:ℝ)*D.q₀)|}
  let H := fun i : ι => i.val.1
  let t := fun i : ι => i.val.2
  have reg : Regular D.a D.b True r (fun _ : ι => D.u) := by
    apply regular_fixed (fun _ _ => D.cutoff.contDiffAt)
    intro _
    exact ⟨D.away _ ⟨D.ha.le,(D.hab.trans D.hb).le⟩ (by simp),
      D.away _ ⟨(D.ha.trans D.hab).le,D.hb.le⟩ (by simp)⟩
  have vel : Regular D.a D.b False r (fun _ : ι => fun x => -(l:ℝ)*D.q x) :=
    (regular_const _).mul (regular_fixed D.smooth (by simp) _)
  obtain ⟨B,hb,bd⟩ := guarded_kernel (H := H) (t := t)
    (v₀ := fun _ => -(l:ℝ)*D.q₀) (φ := fun i => D.angle (H i) l (t i))
    D.pos (fun i => lt_of_lt_of_le zero_lt_one i.property.1)
    (fun i => i.property.2) (by
      intro i x hx
      rw [← mul_sub,neg_mul,abs_neg]
      exact hg x hx) (by
      intro i x hx
      have hh := (((hasDerivAt_id' x).const_mul (t i)).add
        ((D.speed hx).const_mul (H i*l))).const_mul (2*Real.pi)
      unfold angle
      convert hh using 1 <;> first | rfl | ring) reg vel
  refine ⟨B,hb,fun R hr s n h => ?_⟩
  rw [D.entry hm,Int.cast_sub,abs_sub_comm]
  exact bd ⟨(R,(s:ℝ)-n),hr,h⟩


variable {N : ℕ} [NeZero N]

def packetMap (hm : Measurable Φ) (H : ℝ) (l a : ℤ) (J : Finset (ZMod N)) :
    Amplitudes J →ₗᵢ[ℂ] Lattice :=
  (transport hm H l).comp ({
    toFun := synth a 0
    map_add' := by intros; simp [synth,add_smul,Finset.sum_add_distrib]
    map_smul' := by intros; simp [synth,Finset.smul_sum,mul_smul]
    norm_map' := synth_norm a 0 } : Amplitudes J →ₗᵢ[ℂ] Lattice)

def Localized {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (A : U →ₗᵢ[ℂ] Lattice) (P : Lattice → Lattice) (K : ℕ) (e : ℝ) :=
  ∃ R : U →ₗ[ℂ] (ℤ → ℂ), finrank ℂ R.range ≤ 4*K ∧
    ∀ x, R x = 0 → ‖A x - P (A x)‖ ≤ e*‖x‖

theorem position (hm : Measurable Φ) {l : ℤ} (hg : D.guarded l) {p : ℕ} (hp : 0 < p) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ H : ℝ, 1 ≤ H → ∀ K : ℕ, 0 < K →
    ∀ {N : ℕ} [NeZero N], (N:ℝ) ≤ H → ∀ (a : ℤ) (I : Set ℝ),
    (∀ s ∈ Finset.Ico a (a+N), (s:ℝ)/H ∈ I) → ∀ J : Finset (ZMod N),
    (∀ j : J, D.d (freq j.val) = 1) →
    Localized (packetMap hm H l a J) (timeMask (D.tube l H I)) K
      (allowance K (2*p) C + 2*B/H^p) := by
  obtain ⟨B,hb,bd⟩ := D.uniform hm hg (p+1)
  obtain ⟨C,hc,f,j,e⟩ := D.jet (2*p+1)
  refine ⟨C,B,hc,hb,?_⟩
  intro H hH K hk M inst size a I sites J nodes
  have pos : 0 < H := by linarith
  obtain ⟨R,rank,err⟩ := position_localization (r := p) a D.d (by omega) hk hc j e J nodes
    (transport hm H l) (timeMask (D.tube l H I)ᶜ) (mask_norm _) hH hb size (by
      intro s hs n
      change ‖(D.tube l H I)ᶜ.indicator _ n‖ ≤ _
      by_cases hn : n ∈ D.tube l H I
      · rw [indicator_of_notMem (by simpa)]
        rw [norm_zero]; positivity
      rw [indicator_of_mem (mem_compl hn)]
      apply bd H hH s n
      have gap : D.h/2 ≤ |(n:ℝ)/H - (s/H + l*D.q₀)| :=
        le_of_not_gt fun h => hn ⟨_,sites s hs,h⟩
      have g := mul_le_mul_of_nonneg_right gap pos.le
      rw [show (s:ℝ)-n-H*(-(l:ℝ)*D.q₀) =
        -(((n:ℝ)/H - (s/H + l*D.q₀))*H) by field_simp; ring,
        abs_neg,abs_mul,abs_of_pos pos]
      linarith)
  refine ⟨R,rank,fun x hx => ?_⟩
  rw [mask_sub]
  exact err x hx

end SweepBand
#print axioms Chirp.SweepBand.position
end Chirp
#print axioms Chirp.SweepBand.entry
#print axioms Chirp.SweepBand.uniform
