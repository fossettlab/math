import ChirpFactors

open scoped ContDiff
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Expansion

variable {α s t r u : ℝ}

/-- Widen the active interval once, before choosing the integration order or H. -/
def SaddleBand.enlarge (B : SaddleBand α s t) : SaddleBand α (s/2) ((t+α)/2) :=
  ⟨B.pos,by linarith [B.lo],by linarith [B.hi]⟩

/-- The inactive left endpoint must stay above the end speed of the extension. -/
def openBands (α s t r u : ℝ) :=
  Ioo (s/2) ((t+α)/2) ∪ Ioo ((α*extraRadius α r+r)/2) ((u+1)/2)

def forwardFactor (B : SaddleBand α s t) (H : ℝ) :=
  bandGain α (B.enlarge.gain H)

lemma active_margin (ha : 0 < α) (hr : α < r) : α < (α*extraRadius α r+r)/2 := by
  linarith [lt_mul_of_one_lt_right ha (radius_gt ha hr)]

theorem openBands_guard (B : SaddleBand α s t) (hr : α < r) (hu : u < 1) :
    IsOpen (openBands α s t r u) ∧ Icc s t ∪ Icc r u ⊆ openBands α s t r u ∧
    openBands α s t r u ⊆ Ioo 0 α ∪ Ioo α 1 ∧
    openBands α s t r u ⊆ Icc (min (s/2) α) (max α ((u+1)/2)) := by
  have e := active_margin B.pos hr
  have lu : (u+1)/2 < 1 := by linarith
  have inner : Icc s t ∪ Icc r u ⊆ openBands α s t r u :=
    union_subset_union (Icc_subset_Ioo (by linarith [B.lo]) (by linarith [B.hi]))
      (Icc_subset_Ioo (by linarith [radius_lt B.pos hr]) (by linarith))
  refine ⟨isOpen_Ioo.union isOpen_Ioo,inner,
    union_subset_union (Ioo_subset_Ioo B.enlarge.lo.le B.enlarge.hi.le)
      (Ioo_subset_Ioo e.le lu.le),?_⟩
  rintro v (h | h)
  · exact ⟨(min_le_left _ _).trans h.1.le,
      (h.2.trans B.enlarge.hi).le.trans (le_max_left _ _)⟩
  · exact ⟨(min_le_right _ _).trans (e.trans h.1).le,h.2.le.trans (le_max_right _ _)⟩

/-- One extended multiplier and one endpoint symbol on both frequency regions.
The truncation N is one less than the number of integrations by parts. -/
theorem quadratic_expansion (B : SaddleBand α s t) (hr : α < r) (hr' : r < 1) (hu : u < 1)
    {N : ℕ} (hn : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 0 < H → ∀ v ∈ openBands α s t r u,
      ‖chirpSymbol (taper B.pos hr) α H v -
        (sweepUnit α H v * forwardFactor B H v + chirpEndpoint α H N v)‖ ≤
        C*Real.sqrt H/(H:ℝ)^(N+1) := by
  obtain ⟨A,ha,a⟩ := B.enlarge.active_chirp_on hr hr' hn
  have l : α*extraRadius α r < (α*extraRadius α r + r)/2 := by
    linarith [radius_lt B.pos hr]
  have h : (u+1)/2 < 1 := by linarith
  obtain ⟨D,_,d⟩ := inactive_chirp_on B.pos hr l h hn
  refine ⟨max A D,ha.trans (le_max_left _ _),?_⟩
  rintro H hH v (hv | hv)
  · have active := hv.2.trans B.enlarge.hi
    simp only [forwardFactor,bandGain,sweepUnit,if_pos active]
    apply (a H hH v ⟨hv.1.le,hv.2.le⟩).trans
    gcongr
    exact le_max_left _ _
  · have inactive := ((active_margin B.pos hr).trans hv.1).not_gt
    simp only [forwardFactor,bandGain,if_neg inactive,mul_zero,zero_add]
    apply (d H hH v ⟨hv.1.le,hv.2.le⟩).trans
    gcongr
    exact le_max_right _ _

/-- Equation (A.2) with ε = 1/√H and j+2 integrations. Only scalar guard
inequalities are inputs. The taper, cutoff and neighborhood are fixed for all j. -/
theorem quadratic_A2 (ha : 0 < α) (hs : 0 < s) (ht : t < α)
    (hr : α < r) (hr' : r < 1) (hu : u < 1) :
    let B : SaddleBand α s t := ⟨ha,hs,ht⟩
    let U := openBands α s t r u
    IsOpen U ∧ Icc s t ∪ Icc r u ⊆ U ∧ U ⊆ Ioo 0 α ∪ Ioo α 1 ∧
    ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 0 < H → ∀ v ∈ U,
      ‖chirpSymbol (taper ha hr) α H v -
        (sweepUnit α H v * forwardFactor B H v + chirpEndpoint α H (j+1) v)‖ ≤
        C*(1/Real.sqrt H)^(j+1) := by
  intro B U
  obtain ⟨op,sub,away,_⟩ := openBands_guard B hr hu
  refine ⟨op,sub,away,?_⟩
  intro j
  obtain ⟨C,hc,b⟩ := quadratic_expansion B hr hr' hu (Nat.succ_pos j)
  refine ⟨C,hc,?_⟩
  intro H hH v hv
  have h : (1:ℝ) ≤ H := by exact_mod_cast Nat.succ_le_of_lt hH
  have hp := zero_lt_one.trans_le h
  have hq := Real.sqrt_pos.mpr hp
  have le : Real.sqrt H ≤ (H:ℝ) := by nlinarith [Real.sq_sqrt hp.le]
  apply (b H hH v hv).trans
  calc
    _ ≤ C*H/(H:ℝ)^(j+1+1) := by gcongr
    _ = C*(1/(H:ℝ))^(j+1) := by rw [div_pow,one_pow,pow_succ _ (j+1)]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (one_div_le_one_div_of_le hq le) _) hc

/-- Simultaneous control on the very same open bands as the expansion.
The constants bound the slow factors and the errors after differentiation.
There is no derivative estimate asserted for the oscillatory remainder. -/
theorem quadratic_factors (B : SaddleBand α s t) (hr : α < r) (hr' : r < 1)
    (hu : u < 1) (N : ℕ) :
    let U := openBands α s t r u
    (∀ H : ℝ, 0 < H → ∀ v ∈ U,
      ContDiffAt ℝ ∞ (forwardFactor B H) v ∧ ContDiffAt ℝ ∞ (chirpEndpoint α H N) v) ∧
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 1 ≤ H → ∀ v ∈ U,
      ‖iteratedDeriv k (forwardFactor B H - leadingGain α) v‖ ≤ C/H ∧
      ‖iteratedDeriv k (fun w => chirpEndpoint α H N w - endpointLead w / Real.sqrt H) v‖
        ≤ C*Real.sqrt H/H^2 ∧
      ‖iteratedDeriv k (forwardFactor B H) v‖ ≤ C ∧
      ‖iteratedDeriv k (chirpEndpoint α H N) v‖ ≤ C/Real.sqrt H := by
  intro U
  obtain ⟨_,_,away,sub⟩ := openBands_guard B hr hu
  have low : 0 < min (s/2) α := lt_min B.enlarge.lo B.pos
  have high : max α ((u+1)/2) < 1 := max_lt (hr.trans hr') (by linarith)
  have ne (v : ℝ) (hv : v ∈ U) : v ≠ α := by
    rcases away hv with h | h
    · exact h.2.ne
    · exact h.1.ne'
  constructor
  · intro H hH v hv
    exact ⟨bandGain_smooth (ne v hv) _,chirpEndpoint_smooth α hH
      (low.trans_le (sub hv).1) ((sub hv).2.trans_lt high) N⟩
  intro k
  obtain ⟨E,he,e⟩ := bandGain_rate B.enlarge
  obtain ⟨F,hf,f⟩ := chirpEndpoint_rate α low high N k
  obtain ⟨G,hg,g⟩ := bandGain_bound B.enlarge
  obtain ⟨D,hd,d⟩ := chirpEndpoint_bound α low high N k
  let C := E+F+G+D
  refine ⟨C,by unfold C; positivity,?_⟩
  intro H hH v hv
  have hp := zero_lt_one.trans_le hH
  refine ⟨(e H hp v (ne v hv) k).trans ?_,(f H hH v (sub hv)).trans ?_,
    (g H hH v (ne v hv) k).trans ?_,(d H hH v (sub hv)).trans ?_⟩
  · exact div_le_div_of_nonneg_right (by unfold C; linarith) hp.le
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by unfold C; linarith) (Real.sqrt_nonneg H)) (sq_nonneg H)
  · unfold C; linarith
  · exact div_le_div_of_nonneg_right (by unfold C; linarith) (Real.sqrt_nonneg H)

end Expansion
end Chirp
#print axioms Chirp.Expansion.openBands_guard
#print axioms Chirp.Expansion.quadratic_expansion
#print axioms Chirp.Expansion.quadratic_A2
#print axioms Chirp.Expansion.quadratic_factors
