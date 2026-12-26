import SphereSigns

open Set Filter Topology Module
open scoped Classical
noncomputable section
namespace Chirp
namespace Sphere
open Forecast
variable {n : ℕ}

def unit (x : Rn (n+1)) : UnitSphere n :=
  if h : x = 0 then
    ⟨axis (n+1) 0,by rw [Metric.mem_sphere,dist_zero_right,axis_norm (by omega)]⟩
  else ⟨‖x‖⁻¹ • x,by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

lemma unit_neg {x : Rn (n+1)} (h : x ≠ 0) : unit (-x) = -unit x := by
  apply Subtype.ext
  change (unit (-x)).val = -(unit x).val
  simp [unit,h]

lemma unit_cont {x : Rn (n+1)} (h : x ≠ 0) : ContinuousAt unit x := by
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  have a : ContinuousAt (fun y : Rn (n+1) => ‖y‖⁻¹ • y) x :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr h)).smul continuousAt_id
  apply a.congr
  filter_upwards [eventually_ne_nhds h] with y e
  simp [unit,e]

/-- Positive-dimensional Borsuk-Ulam in the existing finite-cut
interface. Normalize the input, take the antipodal difference, and
label by a signed largest coordinate. -/
theorem real_antipodes : Forecast.RealAntipodes := by
  intro n f
  by_contra! bad
  let T := (WithLp.linearEquiv 2 ℝ (Fin (n+1) → ℝ))
  let g := fun x : Rn (n+1+1) => T (f (unit x)-f (unit (-x)))
  have a (x) (h : x ≠ 0) : g x ≠ 0 := by
    unfold g
    rw [unit_neg h]
    exact (map_ne_zero_iff _ T.injective).mpr (sub_ne_zero.mpr (bad _))
  have b (x) (_ : x ≠ 0) : g (-x) = -g x := by simp [g,neg_sub]
  have s (x) (h : x ≠ 0) : ContinuousAt g x := by
    have p := f.continuous.continuousAt.comp (unit_cont h)
    have q := f.continuous.continuousAt.comp
      ((unit_cont (neg_ne_zero.mpr h)).comp (continuousAt_id.neg))
    exact T.toLinearMap.continuous_of_finiteDimensional.continuousAt.comp (p.sub q)
  exact no_coloring _ (color_of_map g a b s)

end Sphere
end Chirp
#print axioms Chirp.Sphere.unit_cont
#print axioms Chirp.Sphere.real_antipodes
