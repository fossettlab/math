import UniformSharp

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast
open Rect Expansion

variable {I O : Finset ℤ} {A : Coeff I →ₗ[ℂ] Coeff O} {α v e C b : ℝ}
  {n k : ℕ} {g : ℂ}

/-- Common hypotheses for deciding a strict count at b e^(k+1). -/
structure Small (C b e : ℝ) : Prop where
  big : 1 ≤ C
  level : 0 < b
  pos : 0 < e
  unit : e ≤ 1
  strong : (b+C)*e < 1/2
  short : (b+C)*e < 1/C
  long : (C+C)*e < b

theorem small_eventually (hc : 1 ≤ C) (hb : 0 < b) :
    ∀ᶠ H : ℕ in atTop, Small C b (eps H) := by
  have p := zero_lt_one.trans_le hc
  filter_upwards [eventually_gt_atTop (0:ℕ),eps_small (b+C) (by norm_num : (0:ℝ) < 1/2),
    eps_small (b+C) (by positivity : 0 < 1/C),eps_small (C+C) hb,
    eps_limit.eventually (gt_mem_nhds zero_lt_one)] with H h u f t a
  exact ⟨hc,hb,eps_pos h,a.le,u,f,t⟩

namespace Sharp
variable (s : Sharp A n α v e C g) (h : Small C b e)
include s h

theorem at_least (k : ℕ) : n ≤ Fintype.card (active A (b*e^(k+1))) := by
  have hb := h.level
  have ep := h.pos
  by_cases t : n = 0
  · exact t ▸ Nat.zero_le _
  have p := s.gap (Nat.pos_of_ne_zero t)
  have m := (abs_le.mp (s.strong (n-1) (by omega))).1
  have u : b*e^(k+1) < A.singularValues (n-1) := by
    linarith [h.strong,mul_le_mul_of_nonneg_left (power_bound ep.le h.unit k) hb.le]
  have := (gt_iff A (by positivity)).mp u
  omega

theorem at_most (k : ℕ) : Fintype.card (active A (b*e^(k+1))) ≤ n+1 := by
  have hb := h.level
  have ep := h.pos
  by_contra! u
  have E := (gt_iff A (by positivity)).mpr u
  rw [s.tail _ (by omega)] at E
  exact (by positivity : 0 ≤ b*e^(k+1)).not_gt E

theorem short (lt : n < k) : b*e^(k+1) < A.singularValues n := by
  have p := h.pos
  have hb := h.level
  have a : b*e + C*e < W α n v := by linarith [h.short,s.weight_lower]
  have u := mul_lt_mul_of_pos_left a (by positivity : 0 < e^(n+1))
  have t : e^(k+1) ≤ e^(n+2) :=
    pow_le_pow_of_le_one p.le h.unit (by omega)
  have z := (abs_le.mp (s.relaxed h.pos h.unit (zero_lt_one.trans_le h.big))).1
  rw [pow_succ e (n+1)] at t z
  linarith [mul_le_mul_of_nonneg_left t hb.le]

theorem long (lt : k < n) : A.singularValues n < b*e^(k+1) := by
  have p := h.pos
  have cp := zero_lt_one.trans_le h.big
  have a := mul_lt_mul_of_pos_right h.long (by positivity : 0 < e^(k+1))
  have t : e^(n+1) ≤ e^(k+2) := pow_le_pow_of_le_one p.le h.unit (by omega)
  have u : e^(n+2) ≤ e^(k+2) := pow_le_pow_of_le_one p.le h.unit (by omega)
  rw [pow_succ e (k+1)] at t u
  linarith [(abs_le.mp (s.relaxed p h.unit cp)).2,mul_le_mul_of_nonneg_left t cp.le,
    mul_le_mul_of_nonneg_left u cp.le,
    mul_le_mul_of_nonneg_left s.weight_upper (by positivity : 0 ≤ e^(n+1))]

end Sharp

end Paths
end Chirp
#print axioms Chirp.Paths.small_eventually
#print axioms Chirp.Paths.Sharp.at_least
#print axioms Chirp.Paths.Sharp.at_most
#print axioms Chirp.Paths.Sharp.short
#print axioms Chirp.Paths.Sharp.long
