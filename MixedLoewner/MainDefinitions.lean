import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

/-! # The operators and local index in the Loewner inequalities

The plane is `ℂ` with its real vector space structure. The local index is the
integer change of argument, in complete turns, around a small positive circle.
-/

noncomputable section
open Complex Set
namespace MixedLoewner.Analytic

/-- The Wirtinger derivative ∂z, using the real Fréchet derivative in directions 1 and i. -/
def dz (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1 - I * fderiv ℝ f z I) / 2

/-- The Wirtinger derivative ∂z̄. -/
def dbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1 + I * fderiv ℝ f z I) / 2

/-- One constant-coefficient mixed factor ∂z + β ∂z̄. -/
def factor (β : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ := dz f z + β * dbar f z

/-- The product of the factors in the coefficient list, acting on f. -/
def mixed : List ℂ → (ℂ → ℂ) → ℂ → ℂ
  | [], f => f
  | β :: bs, f => factor β (mixed bs f)

/-- Regard a real-valued potential as a complex-valued function with zero imaginary part. -/
def asComplex (u : ℂ → ℝ) (z : ℂ) : ℂ := u z

/-- The d-fold iterate of ∂z̄, with the identity at order zero. -/
def positivePowers : ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, f => f
  | n+1, f => dbar (positivePowers n f)

/-- The field vanishes at the origin and is nonzero throughout some punctured disk. -/
def IsolatedZero (f : ℂ → ℂ) : Prop :=
  f 0 = 0 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < ε → f z ≠ 0

/-- A lift to the real argument of the field on a counterclockwise circle. -/
def circleWinding (f : ℂ → ℂ) (r : ℝ) (k : ℤ) : Prop :=
  ∃ a : ℝ → ℝ, ContinuousOn a (Icc 0 (2 * Real.pi)) ∧
    (∀ t ∈ Icc 0 (2 * Real.pi), f (circleMap 0 r t) ≠ 0 ∧
      f (circleMap 0 r t) = (‖f (circleMap 0 r t)‖ : ℂ) * exp ((a t : ℂ) * I)) ∧
    a (2 * Real.pi) - a 0 = 2 * Real.pi * (k : ℝ)

/-- Every sufficiently small counterclockwise circle has winding number k. -/
def HasLocalIndex (f : ℂ → ℂ) (k : ℤ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r < ε → circleWinding f r k

/-- The manuscript's effective degree is the first homogeneous input term
whose mixed derivative is not identically zero. -/
def EffectiveDegree (p : FormalMultilinearSeries ℝ ℂ ℝ) (bs : List ℂ) (M : ℕ) : Prop :=
  (∀ j < M, ∀ z, mixed bs (asComplex (fun w => p j (fun _ => w))) z = 0) ∧
  ∃ z, mixed bs (asComplex (fun w => p M (fun _ => w))) z ≠ 0

end MixedLoewner.Analytic
