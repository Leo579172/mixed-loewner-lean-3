import MixedLoewner.BranchCountDefinitions
import MixedLoewner.MainDefinitions
import MixedLoewner.MainPolynomialDefinitions
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Inputs and half-branch counts for the polynomial index bound -/

noncomputable section
open scoped BigOperators
namespace MixedLoewner
open Analytic Characteristic SlopeOperator

/-- Evaluate a real bivariate polynomial at the Cartesian coordinates of a complex point.
Variable 0 stands for the real coordinate and variable 1 for the imaginary coordinate. -/
def realPolynomialInput (P : MvPolynomial (Fin 2) ℝ) (z : ℂ) : ℝ :=
  MvPolynomial.eval (fun i : Fin 2 => if i = 0 then z.re else z.im) P

/-- The homogeneous piece of degree `M` is the first Taylor piece on which the
mixed operator acts nontrivially. Lower Taylor pieces may be present. -/
def HasPolynomialEffectiveDegree (P : MvPolynomial (Fin 2) ℝ) (bs : List ℂ) (M : ℕ) : Prop :=
  ∃ p : FormalMultilinearSeries ℝ ℂ ℝ,
    HasFPowerSeriesAt (realPolynomialInput P) p 0 ∧ EffectiveDegree p bs M

/-- The number of real half-branches of the effective input, counted with multiplicity.
The effective input is obtained by removing all Taylor terms of degree less than `M`.
Angles in `(0, π]` represent the unoriented tangent lines once.
For each such line, both opposite rays contribute their actual real Puiseux sheet counts. -/
def HasEffectiveHalfBranchCount (P : MvPolynomial (Fin 2) ℝ) (bs : List ℂ)
    (M h : ℕ) : Prop :=
  ∃ (p : FormalMultilinearSeries ℝ ℂ ℝ) (r : ℝ → ℕ) (T : Finset ℝ),
    HasFPowerSeriesAt (realPolynomialInput P) p 0 ∧ EffectiveDegree p bs M ∧
    ActualRayBranches (realPolynomialInput P) p bs (M - bs.length) r ∧
    (∀ t, t ∈ T ↔ t ∈ Set.Ioc 0 Real.pi ∧ angularInput (p M) t = 0) ∧
    h = ∑ t ∈ T, (r t + r (t + Real.pi))

end MixedLoewner
