import CausalAccuracy
import CausalConversion
import SectionFourCorrection

open Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Causal
open ContinuousLinearMap Expansion Paths Counts
open scoped ComplexConjugate
local notation "δ₀" => impulse 0
open Dilation
open Correction
variable {α b δ x C : ℝ} {k H n : ℕ} {c : ℝ → ℂ}

/-- The corrected cut is used at size 2H. The gain guarantee concerns
the original filter through lag H, with its arbitrary direct term. -/
theorem realize_certificate (u : Certificate α k b δ x c C H n) (d : ℂ) :
    ∃ m ≤ n, Stable m H (withDirect d (chirpTap α H)) (damping (2*H)) (b*eps H^(k+1)) := by
  have h := u.positive
  have p := damping_range (show 0 < 2*H by omega)
  let w := withDirect d (correctedTap α k c H)
  have s : ∀ i, 2*H < i → w i = 0 := by
    intro i hi
    simp only [w,withDirect,if_neg (by omega : i ≠ 0),u.pad _ hi]
  have r : Cut (2*H) w n (C*eps H^(k+2)) := by
    unfold Cut w
    rw [direct_hankel]
    exact u.matrix
  obtain ⟨m,hm,f⟩ := conversion s r p.1 p.2
  exact ⟨m,hm,f.relax (by simp [w,withDirect]) (u.gain.direct d) u.room.le⟩

/-- Eventual stable stationary upper bound, with a dimension strictly
below any fraction above the critical curve. -/
theorem section_four_upper (ha : 0 < α) (ht : α < 1) (k : ℕ) (hb : 0 < b)
    (hx : Chirp.curve α k b < x) :
    ∀ᶠ H : ℕ in atTop, ∀ d : ℂ, ∃ m : ℕ, (m:ℝ)/H < x ∧
      Stable m H (withDirect d (chirpTap α H)) (damping (2*H))
        (Chirp.scale (half (k+1)) b H) := by
  obtain ⟨δ,_,_,D,_,_,_,_,_,_,C,_,e⟩ := section_four_correction ha ht k hb hx
  filter_upwards [e] with H a
  obtain ⟨n,u⟩ := a
  intro d
  obtain ⟨m,r,f⟩ := realize_certificate u d
  rw [scale_eq]
  exact ⟨m,(div_le_div_of_nonneg_right (Nat.cast_le.mpr r) (Nat.cast_nonneg H)).trans_lt
    u.rank,f⟩

end Causal
end Chirp
#print axioms Chirp.Causal.realize_certificate
#print axioms Chirp.Causal.section_four_upper
