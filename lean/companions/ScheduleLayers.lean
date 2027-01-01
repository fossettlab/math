import ScheduleSeries

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
namespace Chirp
namespace Schedule

/- Throughout, k denotes j-1. These are T_{k+1}, L_{k+1} and P_k.
The layer length multiplies the indicator even when a weight is zero. -/
def lengthAt (q : ℝ → ℝ) (k : ℕ) (v : ℝ) :=
  min (q v) (max (1 - k*q v) 0)

def portion (q : ℝ → ℝ) (k : ℕ) (v : ℝ) :=
  lengthAt q k v - lengthAt q (k+1) v

def level (q : ℝ → ℝ) (k : ℕ) :=
  1 - ∫ v in Ioo (0:ℝ) 1, lengthAt q k v

def strict (q : ℝ → ℝ) (W : ℕ → ℝ → ℝ) (k : ℕ) (b : ℝ) :=
  level q k + ∫ v in Ioo (0:ℝ) 1, if b < W k v then portion q k v else 0

def weak (q : ℝ → ℝ) (W : ℕ → ℝ → ℝ) (k : ℕ) (b : ℝ) :=
  level q k + ∫ v in Ioo (0:ℝ) 1, if b ≤ W k v then portion q k v else 0

/-- The summand in (6) at j=k+1. -/
def retained (q : ℝ → ℝ) (W : ℕ → ℝ → ℝ) (e t : ℝ) (k : ℕ) :=
  ∫ v in Ioo (0:ℝ) 1, if t < e^(k+1) * W k v then portion q k v else 0

def series (q : ℝ → ℝ) (W : ℕ → ℝ → ℝ) (e t : ℝ) :=
  level q 0 + ∑' k, retained q W e t k

/-- Weights need only be positive where the layer has positive length. -/
structure Layers (q : ℝ → ℝ) (W : ℕ → ℝ → ℝ) : Prop where
  mq : Measurable q
  valid : ∀ v ∈ Ioo (0:ℝ) 1, q v ∈ Icc (0:ℝ) 1
  mw : ∀ k, Measurable (W k)
  positive : ∀ k v, v ∈ Ioo (0:ℝ) 1 → 0 < portion q k v → 0 < W k v

/-- Exactly the weighted zero-tie condition. The level set itself
can have positive Lebesgue measure where the layer vanishes. -/
def NoTies (q : ℝ → ℝ) (W : ℕ → ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ b : ℝ, 0 < b →
    (∫ v in Ioo (0:ℝ) 1, if W k v = b then portion q k v else 0) = 0

variable {q : ℝ → ℝ} {W : ℕ → ℝ → ℝ} {e t : ℝ}

lemma retained_eq (q : ℝ → ℝ) (W : ℕ → ℝ → ℝ) (he : 0 < e) (t : ℝ) :
    retained q W e t = term (level q) (strict q W) e t := by
  funext k
  simp only [retained,term,strict,add_sub_cancel_left,div_lt_iff₀' (pow_pos he (k+1))]

theorem series_eq (q : ℝ → ℝ) (W : ℕ → ℝ → ℝ) (he : 0 < e) (t : ℝ) :
    series q W e t = prediction (level q) (strict q W) e t := by
  rw [series,retained_eq _ _ he,prediction]

namespace Layers
variable (a : Layers q W) {v : ℝ}
include a

lemma length_bounds (k : ℕ) (h : v ∈ Ioo (0:ℝ) 1) :
    lengthAt q k v ∈ Icc (0:ℝ) (1/((k:ℝ)+1)) := by
  have n := (a.valid v h).1
  refine ⟨le_min n (le_max_right _ _),?_⟩
  unfold lengthAt
  rcases le_total (q v) (1/((k:ℝ)+1)) with l|l
  · exact (min_le_left _ _).trans l
  apply (min_le_right _ _).trans
  refine max_le ?_ (by positivity)
  have r := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg k)
  have u : (k:ℝ)*(1/(k+1:ℝ)) + 1/((k:ℝ)+1) = 1 := by field_simp
  linarith

lemma portion_nonneg (k : ℕ) (h : v ∈ Ioo (0:ℝ) 1) : 0 ≤ portion q k v := by
  have n := (a.valid v h).1
  apply sub_nonneg.mpr
  apply min_le_min le_rfl
  apply max_le_max _ le_rfl
  push_cast
  linarith

lemma length_int (k : ℕ) : IntegrableOn (lengthAt q k) (Ioo (0:ℝ) 1) := by
  have h := a.mq
  have m : Measurable (lengthAt q k) := by unfold lengthAt; fun_prop
  refine (integrableOn_const (s := Ioo (0:ℝ) 1) (C := 1/((k:ℝ)+1))
    measure_Ioo_lt_top.ne).integrable.mono' m.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  rw [Real.norm_eq_abs,abs_of_nonneg (a.length_bounds k hv).1]
  exact (a.length_bounds k hv).2

lemma portion_int (k : ℕ) : IntegrableOn (portion q k) (Ioo (0:ℝ) 1) :=
  (a.length_int k).sub (a.length_int (k+1))

theorem jump (k : ℕ) :
    level q k + (∫ v in Ioo (0:ℝ) 1, portion q k v) = level q (k+1) := by
  unfold level portion
  rw [integral_sub (a.length_int k) (a.length_int (k+1))]
  ring

theorem remainder (J : ℕ) : 1-level q J ∈ Icc (0:ℝ) (1/((J:ℝ)+1)) := by
  rw [level,sub_sub_cancel]
  refine ⟨setIntegral_nonneg measurableSet_Ioo (fun v h => (a.length_bounds J h).1),?_⟩
  have r := setIntegral_mono_on (a.length_int J)
    (integrableOn_const (C := 1/((J:ℝ)+1)) measure_Ioo_lt_top.ne)
    measurableSet_Ioo (fun v h => (a.length_bounds J h).2)
  simpa only [setIntegral_const,Real.volume_real_Ioo,sub_zero,max_eq_left zero_le_one,
    smul_eq_mul,one_mul] using r

theorem limit : Tendsto (level q) atTop (𝓝 1) := by
  have t := (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop).const_div_atTop 1
  have z := squeeze_zero (fun k => (a.remainder k).1) (fun k => (a.remainder k).2) t
  simpa only [sub_zero,sub_sub_cancel] using z.const_sub 1

end Layers

end Schedule
end Chirp
#print axioms Chirp.Schedule.series_eq
#print axioms Chirp.Schedule.Layers.length_bounds
#print axioms Chirp.Schedule.Layers.jump
#print axioms Chirp.Schedule.Layers.remainder
#print axioms Chirp.Schedule.Layers.limit
