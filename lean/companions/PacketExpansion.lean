import PacketEdit

open MeasureTheory AddCircle Set Module Filter Topology
open scoped ContDiff
noncomputable section
namespace Chirp
namespace Expansion
local instance : Fact (0 < (1:ℝ)) := ⟨one_pos⟩

variable {α a b : ℝ} {D : SweepBand (reflectedPhase α)} {c : ℝ → ℂ}
  {k H n N : ℕ} [NeZero N] {J : Finset (ZMod N)}

lemma live_inside {z : UnitCircle} (hz : D.d z ≠ 0) : insideBand D (physical z) := by
  let x := (equivIco 1 0 z).val
  have hx : x ∈ Ico (0:ℝ) 1 := by simpa only [zero_add] using (equivIco 1 0 z).property
  have eq : (x : UnitCircle) = z := coe_equivIco
  have hi : x ∈ Ioo D.a D.b := by
    by_contra ho
    have e : D.d x = 0 := (cut_off D ⟨hx.1,hx.2.le⟩ ho).eq_of_nhds
    exact hz (eq ▸ e)
  have e := physical_interior (x := x) ⟨D.ha.trans hi.1,hx.2⟩
  rw [eq] at e
  rwa [insideBand,e,sub_sub_cancel]

/-- One integer step to the right contributes U. The return step is -k,
including the diagonal case k = 0. -/
theorem wave_shift (α H : ℝ) (l d i : ℤ) (x : Amplitudes J) :
    inverseSeries (wave α H (l+d) i J x) =ᵐ[haarAddCircle] fun z =>
      sweepUnit α H (physical z) ^ d * inverseSeries (wave α H l i J x) z := by
  filter_upwards [transport_symbol (phase_measurable α) H (l+d) (synth i 0 x),
    transport_symbol (phase_measurable α) H l (synth i 0 x)] with z e f
  change inverseSeries (wave α H (l+d) i J x) z = _ at e
  change inverseSeries (wave α H l i J x) z = _ at f
  rw [e,f,rotor_shift,mul_assoc]

lemma series_add (x y : Lattice) :
    inverseSeries (x+y) =ᵐ[haarAddCircle] fun z => inverseSeries x z + inverseSeries y z := by
  unfold inverseSeries
  rw [map_add]
  exact Lp.coeFn_add _ _

lemma series_sub (x y : Lattice) :
    inverseSeries (x-y) =ᵐ[haarAddCircle] fun z => inverseSeries x z - inverseSeries y z := by
  unfold inverseSeries
  rw [map_sub]
  exact Lp.coeFn_sub _ _

lemma series_scale (d : ℂ) (x : Lattice) :
    inverseSeries (d • x) =ᵐ[haarAddCircle] fun z => d * inverseSeries x z := by
  unfold inverseSeries
  rw [map_smul]
  exact Lp.coeFn_smul _ _

lemma sqrt_le {H : ℝ} (hh : 1 ≤ H) : Real.sqrt H ≤ H := by
  nlinarith [Real.sq_sqrt (zero_le_one.trans hh)]

namespace Guards
variable (G : Guards α)

/-- Multiplying by the gate first avoids any estimate on derivatives
of the oscillatory remainder or values outside the A.2 region. -/
theorem gated_expansion (hD : covers D G.region) (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 0 < H → ∀ z : UnitCircle,
      ‖D.d z * (G.sharp H (physical z) - (sweepUnit α H (physical z) *
        G.forward H (physical z) + endpoint (α := α) n H (physical z)))‖ ≤ C/(H:ℝ)^n := by
  obtain ⟨A,ha,b⟩ := quadratic_expansion G.active G.hr G.below G.hu hn
  obtain ⟨B,bd⟩ := (Multiplier.circle D.d).bounded
  refine ⟨max B 0*A,by positivity,?_⟩
  intro H hh z
  have ht : (1:ℝ) ≤ H := by exact_mod_cast Nat.succ_le_of_lt hh
  by_cases hz : D.d z = 0
  · rw [hz,zero_mul,norm_zero]; positivity
  rw [norm_mul]
  have aux : ‖D.d z‖ ≤ max B 0 := (bd z).trans (le_max_left _ _)
  refine (mul_le_mul aux (b H hh _ (hD _ (live_inside hz))) (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ ≤ max B 0 * (A * H / (H:ℝ)^(n+1)) := by gcongr; exact sqrt_le ht
    _ = _ := by rw [pow_succ]; field_simp

/-- A.2 applied to the cut-off packet, with the actual Fourier multiplier on
the left. The three terms on the right have yet to be sampled at the nodes. -/
theorem gated_packet (hD : covers D G.region) (hn : 0 < n)
    (R : ReturnBand α k c a b) :
    let g := (G.factors hD n).1
    let d := (G.factors hD n).2.1
    let t := fixed_slow D R.smooth
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, ∀ hh : 0 < H,
      let ht : (1:ℝ) ≤ H := by exact_mod_cast Nat.succ_le_of_lt hh
      ∀ l i : ℤ, ∀ {M : ℕ} [NeZero M] {I : Finset (ZMod M)} (x : Amplitudes I),
      ‖G.correctedOp R hh ((Multiplier.circle D.d).action (wave α H l i I x)) -
        (g.op ht (wave α H (l+1) i I x) + d.op ht (wave α H l i I x) +
         returnScale H k • t.op ht (wave α H (l-k) i I x))‖ ≤ C/(H:ℝ)^n * ‖x‖ := by
  intro g d t
  obtain ⟨C,hc,bd⟩ := G.gated_expansion hD hn
  refine ⟨C,hc,?_⟩
  intro H hh ht l i M inst I x
  let w := fun j => wave α H j i I x
  let z₀ := (Multiplier.circle D.d).action (w l)
  let z₁ := g.op ht (w (l+1))
  let z₂ := d.op ht (w l)
  let z₃ := t.op ht (w (l-k))
  let m := Multiplier.reflect (G.corrected_continuous R hh)
  have right : ‖x‖ = ‖w l‖ := ((wave α H l i I).norm_map x).symm
  rw [right]
  apply Multiplier.estimate
  filter_upwards [series_sub (m.action z₀) (z₁+z₂+returnScale H k • z₃),
    series_add (z₁+z₂) (returnScale H k • z₃),series_add z₁ z₂,series_scale (returnScale H k) z₃,
    m.symbol z₀,(Multiplier.circle D.d).symbol (w l),g.op_symbol ht (w (l+1)),
    d.op_symbol ht (w l),t.op_symbol ht (w (l-k)),
    wave_shift α H l 1 i x,wave_shift α H l (-(k:ℤ)) i x]
    with z sub add sum sc full gate f e u plus minus
  change ‖inverseSeries (m.action z₀ - (z₁+z₂+returnScale H k • z₃)) z‖ ≤ _
  change inverseSeries z₀ z = D.d z * inverseSeries (w l) z at gate
  change inverseSeries z₁ z = _ at f
  change inverseSeries z₂ z = _ at e
  change inverseSeries z₃ z = _ at u
  change inverseSeries (w (l+1)) z = _ at plus
  change inverseSeries (w (l-k)) z = _ at minus
  rw [sub,add,sum,sc,full,gate,f,e,u,plus,minus,zpow_one]
  apply le_trans _ (mul_le_mul_of_nonneg_right (bd H hh z) (norm_nonneg _))
  rw [← norm_mul]
  apply le_of_eq
  congr 1
  change (G.sharp H (physical z) + returnScale H k *
    (c (physical z) * sweepUnit α H (physical z) ^ (-(k:ℤ)))) * _ - _ = _
  unfold gated w
  ring

end Guards
end Expansion
end Chirp
#print axioms Chirp.Expansion.wave_shift
#print axioms Chirp.Expansion.Guards.gated_expansion
#print axioms Chirp.Expansion.Guards.gated_packet
