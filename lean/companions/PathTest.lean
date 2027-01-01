import Chirp
import Transition
import Interlace

open Filter Topology Set
namespace Chirp
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]

/-- A variational test for the least gain, without choosing a singular basis. -/
theorem gain_iff (T : E →L[ℂ] E) (hu : IsUnit T) {t : ℝ} (ht : 0 < t) :
    (∀ x, t * ‖x‖ ≤ ‖T x‖) ↔ t ≤ ‖Ring.inverse T‖⁻¹ := by
  have hp : 0 < ‖Ring.inverse T‖ := norm_pos_iff.mpr (by
    intro h
    have he := Ring.inverse_mul_cancel T hu
    rw [h, zero_mul] at he
    exact zero_ne_one he)
  rw [le_inv_comm₀ ht hp]
  constructor
  · intro h
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    have he := h (Ring.inverse T x)
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel T hu] at he
    exact (le_inv_mul_iff₀ ht).mpr he
  · intro h x
    have he := (Ring.inverse T).le_opNorm (T x)
    rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel T hu] at he
    exact (le_inv_mul_iff₀ ht).mp (he.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))

lemma strict_gain (T : E →L[ℂ] E) (hu : IsUnit T) {t : ℝ} (ht : 0 < t) :
    (∃ r > t, ∀ x, r * ‖x‖ ≤ ‖T x‖) ↔ t < ‖Ring.inverse T‖⁻¹ := by
  constructor
  · rintro ⟨r,hr,h⟩
    exact hr.trans_le ((gain_iff T hu (ht.trans hr)).mp h)
  · intro h
    obtain ⟨r,hr,hr'⟩ := exists_between h
    exact ⟨r,hr,(gain_iff T hu (ht.trans hr)).mpr hr'.le⟩

/-- At a non-tie, every direction passes the threshold precisely on the
contributing side of the quadratic transition. The margin may depend on the horizon. -/
theorem path_test {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [FiniteDimensional ℂ X] [Nontrivial X] (S : X →L[ℂ] X) (n : ℕ) (nil : S^(n+1) = 0) (last : ‖S^n‖ = 1)
    (d g ε : ℕ → ℂ) (D G : ℂ) (hG : G ≠ 0)
    (nz : ∀ᶠ H in atTop, d H ≠ 0) (ep : ∀ᶠ H in atTop, ε H ≠ 0)
    (hd : Tendsto d atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 G))
    (hD : Tendsto (fun H => d H / ε H) atTop (𝓝 D))
    {a v b : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (hb : 0 < b)
    (coeff : ‖D‖^(n+1) / ‖G‖^n = peak a n / wave n v)
    (ne : b * wave n v ≠ peak a n) :
    ∀ᶠ H in atTop, Fintype.card (Forecast.active
      (path S (d H) (g H)).toLinearMap (b * ‖ε H‖^(n+1))) = Module.finrank ℂ X ↔
      b * wave n v < peak a n := by
  have lim := inverse_limit S n nil last d g ε D G hG nz hd hg hD
  rw [coeff] at lim
  have test : ∀ᶠ H in atTop,
      (b < ‖Ring.inverse (path S (d H) (g H))‖⁻¹ / ‖ε H‖^(n+1)) ↔
      b * wave n v < peak a n := by
    rcases lt_or_gt_of_ne ne with h | h
    · filter_upwards [lim.eventually (lt_mem_nhds ((lt_div_iff₀ (wave_pos n hv)).mpr h))]
        with H hH using iff_of_true hH h
    · filter_upwards [lim.eventually (gt_mem_nhds ((div_lt_iff₀ (wave_pos n hv)).mpr h))]
        with H hH using iff_of_false (not_lt.mpr (le_of_lt hH)) (not_lt.mpr h.le)
  filter_upwards [nz, ep, test] with H hn he hi
  obtain ⟨hl,hr⟩ := inverse_formula S n nil (d H) (g H) hn
  have hu : IsUnit (path S (d H) (g H)) := ⟨⟨_, _, hl, hr⟩, rfl⟩
  rw [full_count _ (by positivity)]
  change (∃ r > b * ‖ε H‖^(n+1), ∀ x, r * ‖x‖ ≤ ‖path S (d H) (g H) x‖) ↔ _
  rw [strict_gain _ hu (by positivity), ← lt_div_iff₀ (by positivity : 0 < ‖ε H‖^(n+1))]
  exact hi

end
end Chirp
#print axioms Chirp.gain_iff
#print axioms Chirp.path_test
