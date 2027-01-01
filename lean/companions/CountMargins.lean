import PathBudget

open Module Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Paths
open Forecast
open Rect Expansion

variable {I O : Finset ℤ} {e b C t : ℝ}

lemma count_mono {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [FiniteDimensional ℂ X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [FiniteDimensional ℂ Y] (A : X →ₗ[ℂ] Y) (h : b ≤ t) :
    Fintype.card (active A t) ≤ Fintype.card (active A b) := by
  let f : active A t → active A b := fun i => ⟨i.val,h.trans_lt i.property⟩
  exact Fintype.card_le_of_injective f (fun i j a =>
    Subtype.ext (congrArg (fun z : active A b => z.val) a))

lemma small_between (l : Small C (b/2) e) (u : Small C (2*b) e)
    (p : b/2 ≤ t) (q : t ≤ 2*b) : Small C t e := by
  have m := mul_le_mul_of_nonneg_right (add_le_add_left q C) u.pos.le
  exact ⟨l.big,l.level.trans_le p,u.pos,u.unit,m.trans_lt u.strong,
    m.trans_lt u.short,l.long.trans_le p⟩

end Paths
namespace Rect
namespace Plan
open Forecast Expansion Paths

variable {α η : ℝ} {k H : ℕ} (P : Plan α k) {b t C : ℝ}

lemma count_mono (c : ℝ → ℂ) (h : b ≤ t) :
    P.pathCount H c t ≤ P.pathCount H c b :=
  Finset.sum_le_sum fun i _ => Paths.count_mono (P.path H c i) h

/-- The sharp count comparisons hold simultaneously on an interval
of rescaled thresholds. -/
theorem band_counts (hb : 0 < b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℕ in atTop, ∀ t ∈ Icc (b/2) (2*b),
      let N := P.pathCount H (fun _ => 0) (t*eps H^(k+1))
      P.predicted H (t+C/H) ≤ N ∧ N ≤ P.predicted H (t-C/H) := by
  obtain ⟨C,hc,p⟩ := P.uniform_sharp
  refine ⟨C,hc,?_⟩
  filter_upwards [p,P.ready,small_eventually hc (half_pos hb),
    small_eventually hc (by positivity : 0 < 2*b)] with H u h l a
  intro t ht N
  rw [(scales C h.1).1]
  have sm := small_between l a ht.1 ht.2
  have s (i : P.Slot H) := (u i.1 _ (P.slot_in_tile h i)).sandwich sm k
  exact ⟨Finset.sum_le_sum (fun i _ => (s i).1),Finset.sum_le_sum (fun i _ => (s i).2)⟩

end Plan
end Rect
end Chirp
#print axioms Chirp.Paths.count_mono
#print axioms Chirp.Rect.Plan.band_counts
