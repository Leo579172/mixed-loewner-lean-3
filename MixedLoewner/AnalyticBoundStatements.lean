import MixedLoewner.PositivePowers
import MixedLoewner.MainDefinitions

/-! # Analytic index bounds used in the proof -/

namespace MixedLoewner.Analytic

/-- The mixed statement quantifies over every real analytic germ represented by a
function analytic at zero, every nonempty admissible list, and an isolated zero. -/
def MixedIndexBound : Prop :=
  ∀ (u : ℂ → ℝ) (bs : List ℂ), AnalyticAt ℝ u 0 → bs ≠ [] →
    (∀ β ∈ bs, ‖β‖ < 1) → IsolatedZero (mixed bs (asComplex u)) →
    ∃ k : ℤ, HasLocalIndex (mixed bs (asComplex u)) k ∧ -(bs.length : ℤ) ≤ k

/-- The analytic pure-power target in the conjugate Wirtinger convention. -/
def PureIndexBound : Prop :=
  ∀ (u : ℂ → ℝ) (d : ℕ), AnalyticAt ℝ u 0 → 0 < d →
    IsolatedZero (positivePowers d (asComplex u)) →
    ∃ k : ℤ, HasLocalIndex (positivePowers d (asComplex u)) k ∧ k ≤ (d : ℤ)

end MixedLoewner.Analytic
