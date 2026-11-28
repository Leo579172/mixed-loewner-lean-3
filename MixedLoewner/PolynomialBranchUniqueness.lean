import MixedLoewner.BranchNumberUniqueness
import MixedLoewner.EffectiveInputUniqueness
import MixedLoewner.PolynomialBranchDefinitions

/-! # Uniqueness of the polynomial half-branch count

The polynomial interface admits choices of Taylor representative, finite set
of tangent directions, transverse shears and Puiseux factorizations.
All of these compute the total branch count used in Theorem B.
-/

noncomputable section
open scoped BigOperators
namespace MixedLoewner
open Analytic

/-- A polynomial witness computes the intrinsic count from every Taylor
representation of the polynomial at the origin. -/
theorem HasEffectiveHalfBranchCount.eq_total {P : MvPolynomial (Fin 2) ℝ}
    {bs : List ℂ} {n h : ℕ} (hc : HasEffectiveHalfBranchCount P bs n h)
    {p : FormalMultilinearSeries ℝ ℂ ℝ} (hp : HasFPowerSeriesAt (realPolynomialInput P) p 0) :
    (h : ℤ) = totalRealHalfBranches (effectiveInput (realPolynomialInput P) p n) := by
  obtain ⟨q, r, T, hq, he, hr, hT, rfl⟩ := hc
  have same : effectiveInput (realPolynomialInput P) p n =
      effectiveInput (realPolynomialInput P) q n := by
    simp only [effectiveInput, taylor_partialSum_eq hp hq n]
  rw [same, totalRealHalfBranches_eq_of_preparation he hr T hT]
  simp only [Nat.cast_sum, Nat.cast_add]

/-- Every pair of admissible witnesses for the same polynomial and cutoff
gives the same multiplicity-weighted count. -/
theorem HasEffectiveHalfBranchCount.unique {P : MvPolynomial (Fin 2) ℝ}
    {bs : List ℂ} {n h k : ℕ}
    (hh : HasEffectiveHalfBranchCount P bs n h) (hk : HasEffectiveHalfBranchCount P bs n k) :
    h = k := by
  have witness := hh
  obtain ⟨p, _, _, hp, _⟩ := witness
  exact_mod_cast (hh.eq_total hp).trans (hk.eq_total hp).symm

end MixedLoewner
