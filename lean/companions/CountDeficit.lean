import CountRetained

open Module MeasureTheory Set Filter Topology
open scoped InnerProductSpace Classical
noncomputable section
namespace Chirp
namespace Counts
open Forecast Rect Expansion Paths
variable {α b L η : ℝ} {k H : ℕ} (P : Plan α k) {g : ℝ → ℝ} {v y : ℝ} {r : Tile}

lemma integrated_bounds {a : ℝ} {f d w : ℝ → ℝ} (i : IntegrableOn f (Ioo 0 a))
    (j : IntegrableOn d (Ioo 0 a)) (l : IntegrableOn w (Ioo 0 a))
    (h : ∀ x ∈ Ioo 0 a, f x ≤ d x ∧ d x ≤ f x + w x) :
    (∫ x in Ioo 0 a, f x) ≤ (∫ x in Ioo 0 a, d x) ∧
      (∫ x in Ioo 0 a, d x) ≤ (∫ x in Ioo 0 a, f x) + ∫ x in Ioo 0 a, w x := by
  rw [← integral_add i l]
  exact ⟨setIntegral_mono_on i j measurableSet_Ioo (fun x hx => (h x hx).1),
    setIntegral_mono_on j (i.add l) measurableSet_Ioo (fun x hx => (h x hx).2)⟩

theorem retainedAt_bounds (u : Rule α k g L) (hv : v ∈ Ioo (0:ℝ) 1) :
    retainedAt P g v ≤ densityAt α k g v ∧
    densityAt α k g v ≤ retainedAt P g v + P.missing 0 v := by
  obtain ⟨i,a⟩ := retained_slice P g v
  obtain ⟨j,d⟩ := slice_integral P.parameters.1 P.parameters.2.1 hv k g
  have w := (P.slice (.inl rfl) hv).1.mono_set Ioo_subset_Ico_self
  rw [← a,← d,Plan.missing]
  exact integrated_bounds i j w fun _ hy => retained_bounds P u hv hy

/-- On every fixed plan the full mass exceeds the retained mass by
at most the input deficit from Appendix A. -/
theorem mass_bounds (u : Rule α k g L) :
    retainedMass P g ≤ L ∧ L ≤ retainedMass P g + (2-P.mass 0) := by
  obtain ⟨i,a⟩ := retained_integral P u
  obtain ⟨j,d⟩ := u.total
  obtain ⟨w,c⟩ := P.missing_integral (.inl rfl)
  have h := integrated_bounds i j w fun _ hv => retainedAt_bounds P u hv
  rwa [a,d,c] at h

theorem mass_close (good : P.Good η) (u : Rule α k g L) :
    retainedMass P g ≤ L ∧ L < retainedMass P g + η := by
  obtain ⟨a,b⟩ := mass_bounds P u
  have h := P.coverage good
  rw [P.omitted_eq] at h
  exact ⟨a,by linarith [(P.deficit good (.inr rfl)).1]⟩

end Counts
end Chirp
#print axioms Chirp.Counts.retainedAt_bounds
#print axioms Chirp.Counts.mass_bounds
#print axioms Chirp.Counts.mass_close
