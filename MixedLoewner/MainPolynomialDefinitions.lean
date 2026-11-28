import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

/-! # Homogeneous polynomials on the real plane

A real continuous multilinear form of degree `M` defines a homogeneous polynomial
on `ℂ ≃ ℝ²` by evaluating all of its arguments at the same point.
-/

noncomputable section
namespace MixedLoewner.SlopeOperator

/-- A real angle in its positively oriented unit-circle parameter. -/
def angle (θ : ℝ) : ℂ := ⟨Real.cos θ,Real.sin θ⟩

/-- The homogeneous polynomial represented by a real multilinear form, evaluated on its diagonal. -/
def inputDiagonal {M : ℕ} (P : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℝ) (z : ℂ) : ℂ :=
  P (fun _ => z)

/-- Restriction of the real homogeneous polynomial to its unit-circle angle. -/
def angularInput {M : ℕ} (P : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℝ) (t : ℝ) :=
  P (fun _ => angle t)

end MixedLoewner.SlopeOperator
