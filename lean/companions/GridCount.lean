import Coverage

open MeasureTheory Set Filter Topology
noncomputable section
namespace Chirp
namespace Rect
open Expansion
open scoped Classical

namespace Seg
variable {I : Seg} {N i : ℕ}

def first (I : Seg) (N : ℕ) := ⌈I.lo*N⌉₊
def grid (I : Seg) (N : ℕ) := Finset.Ico (I.first N) ⌈I.hi*N⌉₊
def count (I : Seg) (N : ℕ) := (I.grid N).card
def carriers (I : Seg) (N : ℕ) := (I.grid N).image (fun j : ℕ => (j : ZMod N))

lemma grid_mem (h : 0 < N) :
    i ∈ I.grid N ↔ (i:ℝ)/N ∈ I.pts := by
  have t : (0:ℝ) < N := by exact_mod_cast h
  rw [grid,first,Finset.mem_Ico,Nat.ceil_le,Nat.lt_ceil,pts,mem_Ico,le_div_iff₀ t,div_lt_iff₀ t]

lemma bounds (f : I.fits 0 1) (N : ℕ) :
    I.first N ≤ ⌈I.hi*N⌉₊ ∧ ⌈I.hi*N⌉₊ ≤ N := by
  exact ⟨Nat.ceil_mono (mul_le_mul_of_nonneg_right f.2.1.le (by positivity)),
    Nat.ceil_le.mpr (mul_le_of_le_one_left (by positivity) f.2.2)⟩

lemma grid_lt (f : I.fits 0 1) (hi : i ∈ I.grid N) : i < N :=
  (Finset.mem_Ico.mp hi).2.trans_le (bounds f N).2

lemma count_eq (I : Seg) (N : ℕ) : I.count N = ⌈I.hi*N⌉₊-I.first N := by
  rw [count,grid,Nat.card_Ico]

lemma count_le (f : I.fits 0 1) (N : ℕ) : I.count N ≤ N := by
  rw [count_eq]
  exact (Nat.sub_le _ _).trans (bounds f N).2

/-- The full list of lattice sites in absolute integer coordinates. -/
theorem sites (f : I.fits 0 1) (h : 0 < N) (s : ℤ) :
    s ∈ Finset.Ico (I.first N:ℤ) ((I.first N:ℤ)+I.count N) ↔ (s:ℝ)/N ∈ I.pts := by
  have t : (0:ℝ) < N := by exact_mod_cast h
  have e : (I.first N:ℤ)+I.count N = (⌈I.hi*N⌉₊:ℤ) := by
    rw [count_eq]; have := (bounds f N).1; omega
  rw [e,Finset.mem_Ico,pts,mem_Ico,le_div_iff₀ t,div_lt_iff₀ t]
  have l : 0 ≤ I.lo*N := mul_nonneg f.1 (by positivity)
  by_cases hs : 0 ≤ s
  · lift s to ℕ using hs
    rw [first,Int.ofNat_le,Int.ofNat_lt,Nat.ceil_le,Nat.lt_ceil,Int.cast_natCast]
  have sn : (s:ℝ) < 0 := by exact_mod_cast not_le.mp hs
  exact iff_of_false (fun h => by omega) (fun h => sn.not_ge (l.trans h.1))

/-- Half-open endpoint convention. Each mesh pays less than one unit. -/
theorem count_error (f : I.fits 0 1) (N : ℕ) :
    |(I.count N:ℝ) - N*I.len| < 1 := by
  have t : 0 ≤ I.lo*N := mul_nonneg f.1 (by positivity)
  have u : 0 ≤ I.hi*N := mul_nonneg (f.1.trans f.2.1.le) (by positivity)
  rw [count_eq,Nat.cast_sub (bounds f N).1,first,len,abs_lt]
  constructor <;> linarith [Nat.le_ceil (I.lo*N),Nat.le_ceil (I.hi*N),
    Nat.ceil_lt_add_one t,Nat.ceil_lt_add_one u]

lemma grid_inj (f : I.fits 0 1) (N : ℕ) :
    InjOn (fun j : ℕ => (j : ZMod N)) (I.grid N) := by
  intro i hi j hj e
  have v := congrArg ZMod.val e
  rwa [ZMod.val_natCast_of_lt (grid_lt f hi),ZMod.val_natCast_of_lt (grid_lt f hj)] at v

theorem carrier_count (f : I.fits 0 1) (N : ℕ) :
    (I.carriers N).card = I.count N := Finset.card_image_of_injOn (grid_inj f N)

theorem carrier_mem (f : I.fits 0 1) [NeZero N] (j : ZMod N) :
    j ∈ I.carriers N ↔ (j.val:ℝ)/N ∈ I.pts := by
  rw [carriers,Finset.mem_image,← grid_mem (NeZero.pos N)]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rwa [ZMod.val_natCast_of_lt (grid_lt f hi)]
  exact fun h => ⟨j.val,h,ZMod.natCast_zmod_val _⟩

lemma count_grows (f : I.fits 0 1) : Tendsto I.count atTop atTop := by
  have p := length f
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (((n:ℝ)+1)/I.len))] with N h
  have t := (div_le_iff₀ p).mp h
  have e : (n:ℝ) ≤ I.count N := by linarith [(abs_lt.mp (count_error f N)).1]
  exact_mod_cast e

theorem count_limit (f : I.fits 0 1) :
    Tendsto (fun N : ℕ => (I.count N:ℝ)/N) atTop (𝓝 I.len) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have u : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ u
  filter_upwards [eventually_gt_atTop 0] with N h
  have p : (0:ℝ) < N := by exact_mod_cast h
  rw [Real.norm_eq_abs,div_sub' p.ne',abs_div,abs_of_pos p]
  exact div_le_div_of_nonneg_right (count_error f N).le p.le

end Seg

end Rect
end Chirp
#print axioms Chirp.Rect.Seg.sites
#print axioms Chirp.Rect.Seg.count_error
#print axioms Chirp.Rect.Seg.carrier_count
#print axioms Chirp.Rect.Seg.carrier_mem
#print axioms Chirp.Rect.Seg.count_grows
#print axioms Chirp.Rect.Seg.count_limit
