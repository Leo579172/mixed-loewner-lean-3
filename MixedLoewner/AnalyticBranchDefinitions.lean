import MixedLoewner.BranchCountDefinitions
import MixedLoewner.MainDefinitions
import Mathlib.Algebra.BigOperators.Finprod

/-! # The effective germ and the branch number in Theorem B

The effective input is the tail starting with the first homogeneous Taylor term
on which the mixed derivative acts nontrivially. The branch number is half the
number of real half-branches of its zero set at the origin, with multiplicities.
-/

noncomputable section
open Filter Set
open scoped Topology BigOperators Classical

namespace MixedLoewner
open Analytic Characteristic PuiseuxSheets SlopeOperator

/-- Removing the homogeneous terms of degrees strictly less than `n` gives
the germ of the convergent Taylor tail ∑_{j ≥ n} Uⱼ. -/
def effectiveInput (U : ℂ → ℝ) (p : FormalMultilinearSeries ℝ ℂ ℝ)
    (n : ℕ) : ℂ → ℝ :=
  U - p.partialSum n

/-- `n` and `F` are the effective degree and effective input of Lemma 1.1. -/
def HasEffectiveInput (U : ℂ → ℝ) (bs : List ℂ) (n : ℕ) (F : ℂ → ℝ) : Prop :=
  ∃ p : FormalMultilinearSeries ℝ ℂ ℝ, HasFPowerSeriesAt U p 0 ∧
    EffectiveDegree p bs n ∧ F = effectiveInput U p n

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
