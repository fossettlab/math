import PacketExpansion

open MeasureTheory AddCircle Set Module Filter Topology
open scoped ContDiff
noncomputable section
namespace Chirp
namespace Expansion
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

variable {α a b : ℝ} {D : SweepBand (reflectedPhase α)}
  {k H n N : ℕ} [NeZero N] {J : Finset (ZMod N)} {c : ℝ → ℂ}

lemma return_scale_le (hh : 0 < H) (k : ℕ) : ‖returnScale H k‖ ≤ 1 := by
  have h : 1 ≤ Real.sqrt H := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_le_of_lt hh)
  rw [returnScale,norm_pow,Complex.norm_of_nonneg (by positivity : 0 ≤ 1/Real.sqrt H)]
  exact pow_le_one₀ (by positivity) ((div_le_one (by linarith)).mpr h)

lemma three_errors {y z f d t f' d' t' : Lattice} {s : ℂ} {A B C E F : ℝ}
    (hs : ‖s‖ ≤ 1) (h₀ : ‖y-z‖ ≤ A) (h₁ : ‖z - (f+d+s • t)‖ ≤ B)
    (hf : ‖f-f'‖ ≤ C) (hd : ‖d-d'‖ ≤ E) (ht : ‖t-t'‖ ≤ F) :
    ‖y - (f'+d'+s • t')‖ ≤ A+B+C+E+F := by
  have h : ‖s • (t-t')‖ ≤ F := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans ht
  rw [show y - (f'+d'+s • t') =
    y-z + (z-(f+d+s • t)) + (f-f') + (d-d') + s • (t-t') by rw [smul_sub]; abel]
  apply (norm_add_le _ _).trans
  refine add_le_add ((norm_add_le _ _).trans ?_) h
  refine add_le_add ((norm_add_le _ _).trans ?_) hd
  exact add_le_add ((norm_add_le _ _).trans (add_le_add h₀ h₁)) hf

namespace Guards
variable (G : Guards α)

/-- Absorb the global O(√H) bound by asking for one extra order on the gate.
The A.2 remainder is never multiplied by this global bound. -/
theorem remove_gate (D : SweepBand (reflectedPhase α)) (R : ReturnBand α k c a b) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, ∀ hh : 0 < H, ∀ l i : ℤ,
      ∀ {M : ℕ} [NeZero M] (I : Finset (ZMod M)), (∀ j : I, D.d (freq j.val) = 1) →
        OnLarge (4*(Real.sqrt H+1)) (fun x : Amplitudes I =>
          ‖G.correctedOp R hh (wave α H l i I x) -
            G.correctedOp R hh ((Multiplier.circle D.d).action (wave α H l i I x))‖ ≤
            C/(H:ℝ)^n * ‖x‖) := by
  obtain ⟨A,ha,g⟩ := R.corrected_growth G.hr
  obtain ⟨B,hb,r⟩ := insert_gate D (Nat.succ_pos n)
  refine ⟨A*B,by positivity,?_⟩
  intro H hh l i M inst I nodes
  have ht : (1:ℝ) ≤ H := by exact_mod_cast Nat.succ_le_of_lt hh
  let T := Multiplier.reflect (G.corrected_continuous R hh)
  have bd : ∀ z, ‖T.m z‖ ≤ A*Real.sqrt H := fun z => g H hh (physical z)
  refine (r H ht l i I nodes).mono le_rfl ?_
  intro x hx
  rw [← map_sub]
  refine (T.gain bd _).trans ((mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_)
  calc
    _ ≤ A*(H:ℝ) * (B/(H:ℝ)^(n+1)*‖x‖) := by gcongr; exact sqrt_le ht
    _ = _ := by rw [pow_succ]; field_simp

/-- The forward and diagonal portions of the packet in A.3, at the original nodes. -/
def twoSteps (n H : ℕ) (l i : ℤ) (J : Finset (ZMod N)) :=
  (wave α H (l+1) i J).toLinearMap.comp (nodeMap (G.forward H) J) +
  (wave α H l i J).toLinearMap.comp (nodeMap (endpoint (α := α) n H) J)

/-- The optional return has label l-k and physical scale ε^(k+1). -/
def threeSteps (n H k : ℕ) (c : ℝ → ℂ) (l i : ℤ) (J : Finset (ZMod N)) :=
  G.twoSteps n H l i J +
  returnScale H k • (wave α H (l-k) i J).toLinearMap.comp (nodeMap c J)

theorem threeSteps_apply (n H k : ℕ) (c : ℝ → ℂ) (l i : ℤ) (x : Amplitudes J) :
    G.threeSteps n H k c l i J x =
      wave α H (l+1) i J (physicalDiag (G.forward H) x) +
      wave α H l i J (physicalDiag (chirpEndpoint α H n) x) +
      returnScale H k • wave α H (l-k) i J (physicalDiag c x) := rfl

/-- One group of the corrected chirp. There is no assumption on the number
of carriers, their spacing, the site offset or the transport label.
The endpoint truncation n is fixed before H. -/
theorem corrected_packet (hD : covers D G.region) (hn : 0 < n)
    (R : ReturnBand α k c a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, ∀ hh : 0 < H, ∀ l i : ℤ,
      ∀ {M : ℕ} [NeZero M] (I : Finset (ZMod M)), (∀ j : I, D.d (freq j.val) = 1) →
      ∃ E : Amplitudes I →ₗ[ℂ] Lattice, (finrank ℂ E.range : ℝ) ≤ 16*(Real.sqrt H+1) ∧
        ∀ x, ‖G.correctedOp R hh (wave α H l i I x) - G.threeSteps n H k c l i I x - E x‖
          ≤ C/(H:ℝ)^n * ‖x‖ := by
  obtain ⟨A,ha,cut⟩ := G.remove_gate D R n
  obtain ⟨B,hb,rem⟩ := G.gated_packet hD hn R
  obtain ⟨g,d,_⟩ := G.factors hD n
  obtain ⟨C,hc,f⟩ := g.packet (fun _ _ => le_rfl) hn
  obtain ⟨L,hl,e⟩ := d.packet (by
    intro H hh
    have h := Real.one_le_sqrt.mpr hh
    exact (div_le_one (by linarith)).mpr h) hn
  obtain ⟨T,ht,t⟩ := (fixed_slow D R.smooth).packet (fun _ _ => le_rfl) hn
  refine ⟨A+B+C+L+T,by positivity,?_⟩
  intro H hh l i M inst I nodes
  have hH : (1:ℝ) ≤ H := by exact_mod_cast Nat.succ_le_of_lt hh
  have h := (((cut H hh l i I nodes).inter (f H hH (l+1) i I nodes)).inter
    (e H hH l i I nodes)).inter (t H hH (l-k) i I nodes)
  let Z := (G.correctedOp R hh).comp (wave α H l i I).toLinearMap - G.threeSteps n H k c l i I
  apply OnLarge.edit Z (by positivity : 0 ≤ (A+B+C+L+T)/(H:ℝ)^n)
  refine h.mono (by linarith) ?_
  rintro x ⟨⟨⟨h₀,hf⟩,hd⟩,ht'⟩
  have b := three_errors (return_scale_le hh k) h₀ (rem H hh l i x) hf hd ht'
  simp only [add_div,add_mul]
  exact b

include G in
lemma zero_return : ReturnBand α 0 (fun _ => 0) (1/4) (3/4) :=
  ⟨G.active.pos,by norm_num,by norm_num,contDiff_const,fun _ _ => rfl,by simp⟩

lemma zero_op (hh : 0 < H) :
    G.correctedOp G.zero_return hh = G.sharpOp hh := by
  apply LinearMap.ext
  intro x
  apply (@fourierBasis 1 inferInstance).repr.symm.injective
  apply Lp.ext
  filter_upwards [(Multiplier.reflect (G.corrected_continuous G.zero_return hh)).symbol x,
    (Multiplier.reflect (G.sharp_continuous hh)).symbol x] with z e f
  exact e.trans (by
    refine Eq.trans ?_ f.symm
    simp [Multiplier.reflect,corrected,correctedSymbol,returnSymbol,sharp])

lemma zero_steps (n H : ℕ) (l i : ℤ) (J : Finset (ZMod N)) :
    G.threeSteps n H 0 (fun _ => 0) l i J = G.twoSteps n H l i J := by
  have z : nodeMap (fun _ => 0) J = 0 := by ext x j; simp [nodeMap,physicalDiag]
  simp [threeSteps,z]

/-- Sharp packet estimate with no correction data required. -/
theorem sharp_packet (hD : covers D G.region) (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, ∀ hh : 0 < H, ∀ l i : ℤ,
      ∀ {M : ℕ} [NeZero M] (I : Finset (ZMod M)), (∀ j : I, D.d (freq j.val) = 1) →
      ∃ E : Amplitudes I →ₗ[ℂ] Lattice, (finrank ℂ E.range : ℝ) ≤ 16*(Real.sqrt H+1) ∧
        ∀ x, ‖G.sharpOp hh (wave α H l i I x) - G.twoSteps n H l i I x - E x‖
          ≤ C/(H:ℝ)^n * ‖x‖ := by
  simpa only [G.zero_op,G.zero_steps] using G.corrected_packet hD hn G.zero_return

end Guards
end Expansion
end Chirp
#print axioms Chirp.Expansion.Guards.remove_gate
#print axioms Chirp.Expansion.Guards.threeSteps_apply
#print axioms Chirp.Expansion.Guards.corrected_packet
#print axioms Chirp.Expansion.Guards.sharp_packet
