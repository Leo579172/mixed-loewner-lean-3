import MixedLoewner.MainPrerequisites

/-! # Main Loewner inequalities

Each declaration below is a proposition whose hypotheses and conclusion can be
read here. The theorems in `MainProofs` prove these propositions for every
positive operator order. The local index uses counterclockwise circles.
-/

namespace MixedLoewner
open Analytic

/-- **Theorem A.** Let U be real valued and real analytic near 0 ∈ ℝ² and
suppose that BU has an isolated zero at 0. Then ind₀ BU ≥ −d. Here B is the
product of d factors ∂z + β ∂z̄ with |β| < 1. -/
def TheoremA : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (U : ℂ → ℝ) (bs : List ℂ), bs.length = d →
    AnalyticAt ℝ U 0 → (∀ β ∈ bs, ‖β‖ < 1) →
    IsolatedZero (mixed bs (asComplex U)) →
    ∃! k : ℤ, HasLocalIndex (mixed bs (asComplex U)) k ∧ -(d : ℤ) ≤ k

/-- **Theorem B.** Under the hypotheses of Theorem A, let n and Ueff be the
effective degree and effective input of Lemma 1.1. If n ≥ 2d − 1, the index
of BU is at least b(Ueff) − d. -/
def TheoremB : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (U : ℂ → ℝ) (bs : List ℂ), bs.length = d →
    AnalyticAt ℝ U 0 → (∀ β ∈ bs, ‖β‖ < 1) →
    IsolatedZero (mixed bs (asComplex U)) →
    ∀ (n : ℕ) (Ueff : ℂ → ℝ), HasEffectiveInput U bs n Ueff → 2 * d - 1 ≤ n →
    ∃! k : ℤ, HasLocalIndex (mixed bs (asComplex U)) k ∧
      branchNumber Ueff - (d : ℚ) ≤ (k : ℚ)

/-- The mixed analytic bound under its earlier name. -/
abbrev AnalyticMixedBound : Prop := TheoremA

/-- Pure analytic bound. If the d-th conjugate Wirtinger derivative of a
real-valued, real analytic function has an isolated zero, its index is at most d. -/
def AnalyticPureBound : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (U : ℂ → ℝ), AnalyticAt ℝ U 0 →
    IsolatedZero (positivePowers d (asComplex U)) →
    ∃! k : ℤ, HasLocalIndex (positivePowers d (asComplex U)) k ∧ k ≤ (d : ℤ)

namespace Analytic
open SlopeOperator

/-- For a homogeneous real polynomial of degree at least 2d−1, the real
zero lines counted with multiplicity improve the mixed index bound by their
total when the mixed field is nonzero on the unit circle. Here d is the
length of the nonempty coefficient list. The multilinear form P represents the
polynomial z ↦ P(z, …, z) on the real plane. -/
def HomogeneousPolynomialIndexBound : Prop :=
  ∀ (b : ℂ) (bs : List ℂ),
    let d := (b :: bs).length
    (∀ a ∈ b :: bs, ‖a‖ < 1) → ∀ (M : ℕ), 2 * d - 1 ≤ M →
    ∀ (P : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℝ),
      (∀ t : ℝ, mixed (b :: bs) (inputDiagonal P) (angle t) ≠ 0) →
      ∃ k : ℤ, HasLocalIndex (mixed (b :: bs) (inputDiagonal P)) k ∧
        realDirectionMultiplicity P - (d : ℤ) ≤ k

end Analytic

/-- For any nonempty admissible product of order `d`, a real polynomial with
first effective degree `M ≥ 2d − 1` and isolated output zero has a local index
`k`. Its effective input admits a real half-branch count, and each such count
`h` improves the lower index estimate to `h ≤ 2(k+d)`. -/
def PolynomialBranchBound : Prop :=
  ∀ (P : MvPolynomial (Fin 2) ℝ) (b : ℂ) (bs : List ℂ) (M : ℕ),
    let ops := b :: bs
    let d := ops.length
    let F := mixed ops (asComplex (realPolynomialInput P))
    (∀ v ∈ ops, ‖v‖ < 1) →
    HasPolynomialEffectiveDegree P ops M → 2 * d - 1 ≤ M → IsolatedZero F →
    ∃ k : ℤ, HasLocalIndex F k ∧ (∃ h, HasEffectiveHalfBranchCount P ops M h) ∧
      ∀ h, HasEffectiveHalfBranchCount P ops M h → (h : ℤ) ≤ 2 * (k + (d : ℤ))

end MixedLoewner
