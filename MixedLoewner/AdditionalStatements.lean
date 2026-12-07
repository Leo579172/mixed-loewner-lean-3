import MixedLoewner.MainStatements
import MixedLoewner.AnalyticBranchDefinitions

/-! # Proof-side forms of Theorem B

`TheoremBBranchNumber` is the earlier public form of Theorem B, stated with the
proof-side `branchNumber`. It is proved in every effective degree and converted
to the public `TheoremB` in `StatementBridge`.
`TheoremBHighDegree` records the range certified by the inherited proof.
-/

namespace MixedLoewner
open Analytic

/-- Theorem B with the selected `branchNumber` (earlier public form). -/
def TheoremBBranchNumber : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (U : ℂ → ℝ) (bs : List ℂ), bs.length = d →
    AnalyticAt ℝ U 0 → (∀ β ∈ bs, ‖β‖ < 1) →
    IsolatedZero (mixed bs (asComplex U)) →
    ∀ (n : ℕ) (Ueff : ℂ → ℝ), HasEffectiveInput U bs n Ueff →
    ∃! k : ℤ, HasLocalIndex (mixed bs (asComplex U)) k ∧
      branchNumber Ueff - (d : ℚ) ≤ (k : ℚ)

/-- Previously proved high-effective-degree range of Theorem B. Under the hypotheses of Theorem A, let n and Ueff be the
effective degree and effective input of Lemma 1.1. If n ≥ 2d − 1, the index
of BU is at least b(Ueff) − d. -/
def TheoremBHighDegree : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (U : ℂ → ℝ) (bs : List ℂ), bs.length = d →
    AnalyticAt ℝ U 0 → (∀ β ∈ bs, ‖β‖ < 1) →
    IsolatedZero (mixed bs (asComplex U)) →
    ∀ (n : ℕ) (Ueff : ℂ → ℝ), HasEffectiveInput U bs n Ueff → 2 * d - 1 ≤ n →
    ∃! k : ℤ, HasLocalIndex (mixed bs (asComplex U)) k ∧
      branchNumber Ueff - (d : ℚ) ≤ (k : ℚ)

end MixedLoewner
