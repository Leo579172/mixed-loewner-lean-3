import MixedLoewner.MainPrerequisites

/-! # Main Loewner inequalities

These propositions state Theorems A and B of the paper. They import only the
definition layer in `MainPrerequisites`. The local index uses counterclockwise
circles. Each statement asserts that the index exists and is unique, and then
bounds every index; Theorem B additionally asserts that the effective pair
exists and is unique, and that its real half-branch counts exist, are unique,
and have finite support, so that none of its conclusions is vacuous.
-/

namespace MixedLoewner
open Analytic

/-- **Theorem A.** Let U be real valued and real analytic near 0 ∈ ℝ² and
suppose that BU has an isolated zero at 0, where B is the product of the d ≥ 1
factors ∂z + β ∂z̄ with |β| < 1. Then ind₀ BU exists and ind₀ BU ≥ −d. -/
def TheoremA : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (U : ℂ → ℝ) (bs : List ℂ), bs.length = d →
    AnalyticAt ℝ U 0 → (∀ β ∈ bs, ‖β‖ < 1) →
    IsolatedZero (mixed bs (asComplex U)) →
    (∃! k : ℤ, HasLocalIndex (mixed bs (asComplex U)) k) ∧
    ∀ k : ℤ, HasLocalIndex (mixed bs (asComplex U)) k → -(d : ℤ) ≤ k

/-- **Theorem B.** Under the hypotheses of Theorem A, there is a unique pair
(n, Ueff) consisting of the effective degree and effective input of Lemma 1.1.
For every such pair the index exists and is unique; the real half-branch
counts r_R of Ueff (Definition `def:bU`) exist,
are independent of all choices, and vanish off finitely many lines; and with
b(Ueff) = ½ ∑_R r_R, the index is at least b(Ueff) − d. -/
def TheoremB : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (U : ℂ → ℝ) (bs : List ℂ), bs.length = d →
    AnalyticAt ℝ U 0 → (∀ β ∈ bs, ‖β‖ < 1) →
    IsolatedZero (mixed bs (asComplex U)) →
    (∃! nf : ℕ × (ℂ → ℝ), HasEffectiveInput U bs nf.1 nf.2) ∧
    ∀ (n : ℕ) (Ueff : ℂ → ℝ), HasEffectiveInput U bs n Ueff →
    (∃! k : ℤ, HasLocalIndex (mixed bs (asComplex U)) k) ∧
    (∃! r : ℝ → ℕ, IsRayCount Ueff r) ∧
    (∀ r : ℝ → ℕ, IsRayCount Ueff r → ∃ T : Finset ℝ, IsTangentSupport r T) ∧
    ∀ (k : ℤ) (r : ℝ → ℕ) (T : Finset ℝ),
      HasLocalIndex (mixed bs (asComplex U)) k → IsRayCount Ueff r →
      IsTangentSupport r T →
      (halfBranchTotal r T : ℚ) / 2 - (d : ℚ) ≤ (k : ℚ)

end MixedLoewner
