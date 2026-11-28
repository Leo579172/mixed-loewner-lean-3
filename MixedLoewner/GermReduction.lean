import MixedLoewner.Analytic
import MixedLoewner.Assembly

/-! # Interface between analytic germs and separation data

The realization statement below is an **open obligation**. It explicitly asks
for the index and analytic/numerical data required for that individual germ.
From any proof of realization the two target inequalities follow. The project
does not introduce an axiom asserting realization. -/
namespace MixedLoewner.Analytic

def GermRealization : Prop :=
  ∀ (u : ℂ → ℝ) (bs : List ℂ), AnalyticAt ℝ u 0 → bs ≠ [] →
    (∀ β ∈ bs, ‖β‖ < 1) → IsolatedZero (mixed bs (asComplex u)) →
    ∃ k : ℤ, HasLocalIndex (mixed bs (asComplex u)) k ∧
      (Nonempty (HighDegreeData bs.length k) ∨ Nonempty (LowDegreeData bs.length k))

theorem mixed_of_realization (realize : GermRealization) : MixedIndexBound := by
  intro u bs analytic nonempty admissible isolated
  obtain ⟨k, index, certificate⟩ := realize u bs analytic nonempty admissible isolated
  refine ⟨k, index, ?_⟩
  rcases certificate with high | low
  · obtain ⟨c⟩ := high
    exact c.ordinary
  · obtain ⟨c⟩ := low
    exact c.ordinary

theorem pure_of_realization (realize : GermRealization) : PureIndexBound :=
  pure_of_mixed (mixed_of_realization realize)

end MixedLoewner.Analytic
