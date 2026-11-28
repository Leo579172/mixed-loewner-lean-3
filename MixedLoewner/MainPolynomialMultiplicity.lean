import MixedLoewner.MainPolynomialDefinitions
import Mathlib.Analysis.Analytic.Order
import Mathlib.Algebra.BigOperators.Finprod

/-! # Multiplicity of the real zero lines of a homogeneous polynomial -/

noncomputable section
open Set Real
open scoped Classical BigOperators
namespace MixedLoewner.Analytic
open SlopeOperator

/-- The order of vanishing of a real analytic function at an angle. The default
value for a nonanalytic germ or a germ that vanishes identically is zero. -/
def angularMultiplicity (f : ℝ → ℝ) (t : ℝ) : ℕ :=
  if h : AnalyticAt ℝ f t then h.order.toNat else 0

/-- Total multiplicity of the real zero lines of a nonzero homogeneous binary
form. Each line has exactly one representative angle in the interval (0, π].
Angles where the polynomial is nonzero contribute zero. -/
def realDirectionMultiplicity {M : ℕ}
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℝ) : ℤ :=
  ∑ᶠ t : ℝ, if t ∈ Ioc 0 π then (angularMultiplicity (angularInput P) t : ℤ) else 0

end MixedLoewner.Analytic
