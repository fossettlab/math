import MaskMargin

open Set Filter Topology Module
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Causal
open Expansion Paths Counts Correction
variable {τ ρ r : ℝ}

lemma log_derivative (τ : ℝ) (h : 0 ≤ r) (l : r < 1) :
    HasDerivAt (fun x : ℝ => τ*(1/2 * Real.log ((1+x)/(1-x))))
      (τ * (1-r^2)⁻¹) r := by
  have a : 0 < 1+r := by linarith
  have b : 0 < 1-r := by linarith
  have c : 0 < 1-r^2 := by nlinarith
  have s := ((hasDerivAt_id' r).const_add 1).div ((hasDerivAt_id' r).const_sub 1) b.ne'
  have e := ((s.log (div_pos a b).ne').const_mul (1/2)).const_mul τ
  convert! e using 1
  simp only [Pi.div_apply]
  field_simp
  ring

/-- Integrate a radial derivative bound by comparison with the explicit
logarithmic primitive on the same closed interval. -/
theorem integrate_radius {f f' : ℝ → ℂ} (hp : 0 ≤ ρ) (hu : ρ < 1)
    (h : ∀ r, HasDerivAt f (f' r) r) (a : f 0 = 0)
    (b : ∀ r ∈ Icc 0 ρ, ‖f' r‖ ≤ τ * (1-r^2)⁻¹) :
    ‖f ρ‖ ≤ τ * Real.artanh ρ := by
  let B := fun x : ℝ => τ*(1/2 * Real.log ((1+x)/(1-x)))
  have d (r : ℝ) (e : r ∈ Icc 0 ρ) :
      HasDerivAt B (τ * (1-r^2)⁻¹) r :=
    log_derivative τ e.1 (e.2.trans_lt hu)
  have z : ‖f 0‖ ≤ B 0 := by simp [a,B]
  rw [Real.artanh_eq_half_log (show ρ ∈ Icc (-1) 1 from ⟨by linarith,hu.le⟩)]
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (a := 0) (b := ρ) (f' := f') (B' := fun r => τ * (1-r^2)⁻¹)
    (fun x _ => (h x).continuousAt.continuousWithinAt)
    (fun x _ => (h x).hasDerivWithinAt) z
    (fun x hx => (d x hx).continuousAt.continuousWithinAt)
    (fun x hx => (d x ⟨hx.1,hx.2.le⟩).hasDerivWithinAt)
    (fun x hx => b x ⟨hx.1,hx.2.le⟩) (show ρ ∈ Icc 0 ρ from ⟨hp,le_rfl⟩)

end Causal
end Chirp
#print axioms Chirp.Causal.log_derivative
#print axioms Chirp.Causal.integrate_radius
