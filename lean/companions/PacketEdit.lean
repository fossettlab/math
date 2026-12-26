import LatticeSymbol

open MeasureTheory AddCircle Set Module Filter Topology
open scoped ContDiff
noncomputable section
namespace Chirp
namespace Expansion
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

open Submodule

/-- A property on an input subspace of codimension at most r. -/
def OnLarge {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (r : ℝ) (P : V → Prop) :=
  ∃ S : Submodule ℂ V, (finrank ℂ V : ℝ) ≤ finrank ℂ S + r ∧ ∀ x ∈ S, P x

namespace OnLarge

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {r s : ℝ} {P Q : V → Prop}

lemma of_kernel (R : V →ₗ[ℂ] (ℤ → ℂ)) (hr : (finrank ℂ R.range : ℝ) ≤ r)
    (h : ∀ x, R x = 0 → P x) : OnLarge r P := by
  refine ⟨R.ker,?_,h⟩
  have e := congrArg Nat.cast (R.finrank_range_add_finrank_ker) (α := ℕ) (β := ℝ)
  rw [Nat.cast_add] at e
  linarith

lemma inter (h : OnLarge r P) (g : OnLarge s Q) :
    OnLarge (r+s) (fun x => P x ∧ Q x) := by
  obtain ⟨S,a,b⟩ := h
  obtain ⟨T,c,d⟩ := g
  refine ⟨S ⊓ T,?_,fun x hx => ⟨b x hx.1,d x hx.2⟩⟩
  have e : (finrank ℂ ↥(S ⊔ T) : ℝ) + finrank ℂ ↥(S ⊓ T) =
      (finrank ℂ S : ℝ) + finrank ℂ T := by exact_mod_cast finrank_sup_add_finrank_inf_eq S T
  have m : (finrank ℂ ↥(S ⊔ T) : ℝ) ≤ finrank ℂ V := by exact_mod_cast (S ⊔ T).finrank_le
  linarith

lemma mono (h : OnLarge r P) (hs : r ≤ s) (f : ∀ x, P x → Q x) : OnLarge s Q := by
  obtain ⟨S,a,b⟩ := h
  exact ⟨S,by linarith,fun x hx => f _ (b x hx)⟩

/-- A single linear correction for all inputs. Any subsequent row mask
is contractive, and applying it to the correction cannot increase rank. -/
theorem edit (T : V →ₗ[ℂ] Lattice) {e : ℝ} (he : 0 ≤ e)
    (h : OnLarge r (fun x => ‖T x‖ ≤ e * ‖x‖)) :
    ∃ F : V →ₗ[ℂ] Lattice, (finrank ℂ F.range : ℝ) ≤ r ∧
      ∀ x, ‖T x - F x‖ ≤ e * ‖x‖ := by
  obtain ⟨S,hs,b⟩ := h
  let F := T - T.comp S.starProjection.toLinearMap
  refine ⟨F,?_,?_⟩
  · have sub : S ≤ F.ker := by
      intro x hx
      change T x - T (S.starProjection x) = 0
      rw [S.starProjection_eq_self_iff.mpr hx,sub_self]
    have m : (finrank ℂ S : ℝ) ≤ finrank ℂ F.ker := by exact_mod_cast finrank_mono sub
    have d : (finrank ℂ F.range : ℝ) + finrank ℂ F.ker = finrank ℂ V := by
      exact_mod_cast F.finrank_range_add_finrank_ker
    linarith
  · intro x
    change ‖T x - (T x - T (S.starProjection x))‖ ≤ _
    rw [sub_sub_cancel]
    exact (b _ (S.starProjection_apply_mem x)).trans
      (mul_le_mul_of_nonneg_left (S.norm_starProjection_apply_le x) he)

end OnLarge

variable {α : ℝ} {D : SweepBand (reflectedPhase α)}
  {F : ℝ → ℝ → ℂ} {ρ : ℝ → ℝ} {N : ℕ} [NeZero N] {J : Finset (ZMod N)}

def wave (α H : ℝ) (l a : ℤ) (J : Finset (ZMod N)) :=
  SweepBand.packetMap (phase_measurable α) H l a J

def nodeMap (f : ℝ → ℂ) (J : Finset (ZMod N)) : Amplitudes J →ₗ[ℂ] Amplitudes J where
  toFun := physicalDiag f
  map_add' x y := by ext j; simp [physicalDiag,mul_add]
  map_smul' c x := by ext j; simp [physicalDiag,mul_left_comm]

def SlowOn.op (h : SlowOn D F ρ) {H : ℝ} (hh : 1 ≤ H) :=
  (Multiplier.circle (h.symbol hh)).action

lemma SlowOn.op_symbol (h : SlowOn D F ρ) {H : ℝ} (hh : 1 ≤ H) (y : Lattice) :
    inverseSeries (h.op hh y) =ᵐ[haarAddCircle] fun z =>
      gated D (F H) z * inverseSeries y z :=
  (Multiplier.circle (h.symbol hh)).symbol y

lemma no_mask (y : Lattice) : timeMask univ y = y := by
  apply lp.ext
  funext i
  change univ.indicator y i = y i
  simp

theorem SlowOn.packet (h : SlowOn D F ρ) (hρ : ∀ H, 1 ≤ H → ρ H ≤ 1)
    {p : ℕ} (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, ∀ hh : 1 ≤ H, ∀ l a : ℤ,
      ∀ {M : ℕ} [NeZero M] (I : Finset (ZMod M)), (∀ j : I, D.d (freq j.val) = 1) →
        OnLarge (4*(Real.sqrt H+1)) (fun x : Amplitudes I =>
          ‖h.op hh (wave α H l a I x) - wave α H l a I (physicalDiag (F H) x)‖ ≤
            C/H^p * ‖x‖) := by
  obtain ⟨C,hc,b⟩ := h.localize (phase_measurable α) hp
  refine ⟨C,hc,?_⟩
  intro H hh l a M inst I nodes
  obtain ⟨R,r,e⟩ := b H hh l a I nodes
  refine OnLarge.of_kernel R r ?_
  intro x hx
  have t := e x hx _ (h.op_symbol hh (wave α H l a I x)) univ
  rw [no_mask] at t
  exact t.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_of_le_one_right hc (hρ H hh)) (by positivity))
    (norm_nonneg _))

/-- Inserting the frequency cutoff itself is the special case F = 1. -/
theorem insert_gate (D : SweepBand (reflectedPhase α)) {p : ℕ} (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 1 ≤ H → ∀ l a : ℤ,
      ∀ {M : ℕ} [NeZero M] (I : Finset (ZMod M)), (∀ j : I, D.d (freq j.val) = 1) →
        OnLarge (4*(Real.sqrt H+1)) (fun x : Amplitudes I =>
          ‖wave α H l a I x - (Multiplier.circle D.d).action (wave α H l a I x)‖ ≤
            C/H^p * ‖x‖) := by
  let h := fixed_slow D (contDiff_const (c := (1:ℂ)))
  obtain ⟨C,hc,b⟩ := h.packet (fun _ _ => le_rfl) hp
  refine ⟨C,hc,?_⟩
  intro H hh l a M inst I nodes
  have eq : h.symbol hh = D.d := by ext z; simp [SlowOn.symbol,gated]
  refine (b H hh l a I nodes).mono le_rfl ?_
  intro x hx
  have s : physicalDiag (fun _ => 1) x = x := by ext j; simp [physicalDiag]
  rw [SlowOn.op,eq,s,norm_sub_rev] at hx
  exact hx

end Expansion
end Chirp
#print axioms Chirp.Expansion.OnLarge.edit
#print axioms Chirp.Expansion.SlowOn.packet
#print axioms Chirp.Expansion.insert_gate
