import MixedLoewner.MainBranchPreparationDefinitions
import MixedLoewner.MainBranchDefinitions
import Mathlib.Algebra.BigOperators.Finprod

/-! # Proof-side branch number

These definitions are no longer part of the public statement layer. The public
Theorem B uses the relational counts of `MainBranchDefinitions`;
`StatementBridge` proves `RealRayCount ↔ HasRealRayCount` and
`branchNumber F = halfBranchTotal r T / 2`. `effectiveInput` and
`HasEffectiveInput` moved, unchanged, to `MainBranchDefinitions`.
-/

noncomputable section
open Filter Set
open scoped Topology BigOperators Classical

namespace MixedLoewner
open Analytic Characteristic PuiseuxSheets SlopeOperator

/-- The positive horizontal real Puiseux sheets of the rotated effective germ
`F` have total multiplicity `h` in a transverse preparation. Equal sheets are
counted separately. The rotation assigns angle `t` to the positive horizontal ray. -/
def HasRealRayCount (F : ℂ → ℝ) (t : ℝ) (h : ℕ) : Prop :=
  ∃ (τ : ℝ) (A : GermPair),
    realInput A.input =ᶠ[𝓝 0] rotInput (angle t) F ∘ tangentShear τ ∧
    A.axisRealCount = h

/-- Select a prepared count on the oriented ray. The default handles germs
with no transverse preparation on this ray. -/
def rayBranchCount (F : ℂ → ℝ) (t : ℝ) : ℕ :=
  if h : ∃ n, HasRealRayCount F t n then Nat.find h else 0

/-- The multiplicity-weighted total of real half-branches. The angular
interval (0,π] visits each tangent line once and counts both of its rays. -/
def totalRealHalfBranches (F : ℂ → ℝ) : ℤ :=
  ∑ᶠ t : ℝ, if t ∈ Ioc 0 Real.pi then
    ((rayBranchCount F t + rayBranchCount F (t + Real.pi) : ℕ) : ℤ) else 0

/-- The number b(F) in the manuscript, expressed as an exact rational half
of the total number of real half-branches with multiplicity. -/
def branchNumber (F : ℂ → ℝ) : ℚ :=
  (totalRealHalfBranches F : ℚ) / 2

end MixedLoewner
