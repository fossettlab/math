import CausalIntegral
import CausalGeometric

open Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Causal
open ContinuousLinearMap Expansion Paths Counts
open scoped ComplexConjugate
local notation "δ₀" => impulse 0
variable {E : Op} {τ ρ r : ℝ} {z w : ℂ} {N : ℕ}

def part (E : Op) (l : ℕ) (r : ℝ) :=
  E δ₀ l * (r:ℂ)^(l+1) / ((l:ℂ)+1)

def radial (E : Op) (N : ℕ) (w : ℂ) (r : ℝ) :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, part E (i+j) r * w^(i+j+1)

lemma part_derivative (E : Op) (l : ℕ) (w : ℂ) (r : ℝ) :
    HasDerivAt (fun u => part E l u * w^(l+1))
      (w * (E δ₀ l * ((r:ℂ)*w)^l)) r := by
  have a := ((((hasDerivAt_pow (l+1) r).ofReal_comp).const_mul
    (E δ₀ l)).div_const ((l:ℂ)+1)).mul_const (w^(l+1))
  have z : (l:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
  simp only [Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_add,
    Complex.ofReal_one,Complex.ofReal_natCast,
    Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at a
  unfold part
  convert! a using 1
  field_simp
  ring

theorem radial_derivative (E : Op) (N : ℕ) (w : ℂ) (r : ℝ) :
    HasDerivAt (radial E N w) (w * testSum E N (r*w)) r := by
  unfold radial testSum
  simp only [Finset.mul_sum]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => part_derivative E (i+j) w r

theorem radial_gain (e : Laurent E) (ht : 0 ≤ τ) (g : ∀ x, ‖E x‖ ≤ τ*‖x‖)
    (hp : 0 ≤ ρ) (hu : ρ < 1) (N : ℕ) (hw : ‖w‖ = 1) :
    ‖radial E N w ρ‖ ≤ τ * Real.artanh ρ := by
  apply integrate_radius (f' := fun r => w * testSum E N (r*w)) hp hu
    (radial_derivative _ _ _)
  · simp [radial,part]
  intro r hr
  have f : ‖(r:ℂ)*w‖ = r := by rw [norm_mul,hw,mul_one,Complex.norm_of_nonneg hr.1]
  rw [norm_mul,hw,one_mul]
  have b := test_bound e ht g N (f.trans_lt (hr.2.trans_lt hu))
  rwa [f] at b

end Causal
end Chirp
#print axioms Chirp.Causal.part_derivative
#print axioms Chirp.Causal.radial_derivative
#print axioms Chirp.Causal.radial_gain
