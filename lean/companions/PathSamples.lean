import PathRatio

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast
open Rect Expansion

def eps (H : ℕ) := 1 / Real.sqrt (H:ℝ)

lemma eps_pos {H : ℕ} (h : 0 < H) : 0 < eps H := by unfold eps; positivity

lemma eps_limit : Tendsto eps atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

lemma eps_small (A : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ H : ℕ in atTop, A*eps H < b := by
  have q := eps_limit.const_mul A
  rw [mul_zero] at q
  exact q.eventually (gt_mem_nhds hb)

lemma scales (A : ℝ) {H : ℕ} (h : 0 < H) :
    A/H = A*(eps H)^2 ∧ A*Real.sqrt H/(H:ℝ)^2 = A*(eps H)^3 := by
  have p : 0 < (H:ℝ) := by exact_mod_cast h
  have u : 0 < Real.sqrt H := Real.sqrt_pos.mpr p
  unfold eps
  constructor
  · rw [div_pow,one_pow,Real.sq_sqrt p.le,mul_one_div]
  field_simp
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt p.le]

/-- All local assumptions for the scalar estimates. In the application
these hold uniformly for every frequency on every retained rectangle. -/
structure Point (I O : Finset ℤ) (n : ℕ) (α v B e : ℝ) (g d : ℂ) : Prop where
  shape : Shape I O n
  pos : 0 < α
  sweep : α < 1
  freq : v ∈ Ioo (0:ℝ) 1
  active : 0 < n → v < α
  support : ∀ k : ℕ, k * speedAt α v < 1 → k ≤ n+1
  lower : v < α → 1/2 ≤ ‖g‖
  rates : Rates B e g d (leadingGain α v) (endpointLead v)

namespace Point
variable {I O : Finset ℤ} {n k : ℕ} {α v B e : ℝ} {g d : ℂ}
  (s : Point I O n α v B e g d)

include s

lemma nz (h : 0 < n) : g ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (s.lower (s.active h)))

lemma small : ‖-d/g‖ ≤ 1 := s.rates.ratio.trans s.rates.small

lemma weight : ‖coefficient α n v‖ = W α n v := coefficient_norm s.pos s.freq s.active

end Point

end Paths
end Chirp
#print axioms Chirp.Paths.eps_limit
#print axioms Chirp.Paths.scales
#print axioms Chirp.Paths.Point.weight
