import MixedLoewner.Drift
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity

/-!
# Polynomial leading terms for a signed drift

The order is read from the least nonzero coefficient of the Taylor polynomial
at the chosen point. This file supplies the `hDerivative` input to the
finite sign lemma from an equality of actual real polynomials.
-/
namespace MixedLoewner.PolynomialDrift

open Polynomial

noncomputable def rightPositive (p : Polynomial ℝ) : Bool :=
  decide (0 < p.coeff p.natTrailingDegree)

private theorem sameSide (α a r : ℝ) (hα : 0 ≤ α) (hr : r ≠ 0)
    (hs : a = 0 ∨ decide (0 < a) = decide (0 < r)) :
    α*a+r ≠ 0 ∧ (0 < α*a+r ↔ 0 < r) := by
  rcases hs with hz | hs
  · simpa [hz] using hr
  · by_cases hpos : 0 < r
    · have ha : 0 < a := by
        by_contra h
        simp [h, hpos] at hs
      have hc := add_pos_of_nonneg_of_pos (mul_nonneg hα ha.le) hpos
      simp [hc, hc.ne', hpos]
    · have hneg : r < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hr
      have ha : a ≤ 0 := by
        apply le_of_not_gt; intro h
        simp [h, hpos] at hs
      have hc := add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hα ha) hneg
      simp [hc.ne, not_lt_of_gt hc, hpos]

/-- Leading order and sign of a primitive in the two cases where cancellation
in its derivative is excluded. All orders refer to actual polynomial coefficients. -/
theorem derivativeLeading (A P R : Polynomial ℝ) (α : ℝ)
    (hα : 0 ≤ α) (hP : P ≠ 0) (hR : R ≠ 0)
    (hder : P.derivative = Polynomial.C α * A + R)
    (hc : 0 < P.natTrailingDegree)
    (hdom : R.natTrailingDegree < A.natTrailingDegree ∨
      (R.natTrailingDegree = A.natTrailingDegree ∧
        rightPositive R = rightPositive A)) :
    P.natTrailingDegree = R.natTrailingDegree + 1 ∧
      rightPositive P = rightPositive R := by
  classical
  have hcoeff (n : Nat) :
      P.coeff (n+1) * ((n : ℝ)+1) = α*A.coeff n + R.coeff n := by
    have h := congrArg (fun Q : Polynomial ℝ => Q.coeff n) hder
    simpa [coeff_derivative, coeff_add, coeff_C_mul] using h
  have hle : R.natTrailingDegree ≤ A.natTrailingDegree := by
    rcases hdom with h | ⟨h, _⟩ <;> omega
  have hlow (j : Nat) (hj : j < R.natTrailingDegree + 1) : P.coeff j = 0 := by
    cases j with
    | zero => exact coeff_eq_zero_of_lt_natTrailingDegree hc
    | succ j =>
      have hA0 : A.coeff j = 0 := coeff_eq_zero_of_lt_natTrailingDegree (by omega)
      have hR0 : R.coeff j = 0 := coeff_eq_zero_of_lt_natTrailingDegree (by omega)
      have h := hcoeff j
      have hden : (j:ℝ)+1 ≠ 0 := by positivity
      simpa [hA0,hR0,hden] using h
  have hcase : A.coeff R.natTrailingDegree = 0 ∨
      decide (0 < A.coeff R.natTrailingDegree) =
        decide (0 < R.coeff R.natTrailingDegree) := by
    rcases hdom with h | ⟨h, hs⟩
    · exact Or.inl (coeff_eq_zero_of_lt_natTrailingDegree h)
    · right
      unfold rightPositive at hs
      simpa only [h] using hs.symm
  obtain ⟨hnz, hpos⟩ := sameSide α _ _ hα (coeff_natTrailingDegree_ne_zero.mpr hR) hcase
  have hden : 0 < (R.natTrailingDegree : ℝ)+1 := by positivity
  rw [← hcoeff] at hnz hpos
  have hp1 : P.coeff (R.natTrailingDegree+1) ≠ 0 := by
    intro hz
    simp [hz] at hnz
  have hord : P.natTrailingDegree = R.natTrailingDegree+1 := by
    apply Nat.le_antisymm (natTrailingDegree_le_of_ne_zero hp1)
    apply Nat.le_of_not_gt
    intro h
    exact (coeff_natTrailingDegree_ne_zero.mpr hP) (hlow _ h)
  refine ⟨hord, ?_⟩
  unfold rightPositive
  rw [hord]
  simp only [mul_pos_iff_of_pos_right hden] at hpos
  simp only [hpos]

/-- Translation puts the calculation at any real argument into the preceding
Taylor coordinate; no choice of root isolation radius is needed here. -/
theorem translateDerivative (z α : ℝ) (A P R : Polynomial ℝ)
    (h : P.derivative = Polynomial.C α * A + R) :
    (taylor z P).derivative = Polynomial.C α * taylor z A + taylor z R := by
  simp [taylor_apply, derivative_comp, h]

/-- Inequality (3) instantiated at a point of three real polynomials, with
the smaller-packet bounds still exposed in their natural form. The two
analytic transfer hypotheses occur only at a common site. -/
theorem polynomialPointwise (z α : ℝ) (A P R : Polynomial ℝ)
    (site : Drift.SiteKind) (k m : Nat) (D : Int)
    (hα : 0 ≤ α) (hP : taylor z P ≠ 0) (hR : taylor z R ≠ 0)
    (hder : P.derivative = Polynomial.C α * A + R)
    (hk : 1 ≤ k) (hSize : D ≤ (m : Int))
    (hOrder : match site with
      | .common => (taylor z A).natTrailingDegree = m+k
      | .privateZero => 0 < (taylor z A).natTrailingDegree
      | .outside => (taylor z A).natTrailingDegree = 0)
    (hExit : site = .common → (taylor z P).natTrailingDegree = 0 →
      D ≤ Drift.signedCap m k (rightPositive (taylor z A)) (rightPositive (taylor z P)))
    (hChild : site = .common → 0 < (taylor z P).natTrailingDegree →
      (taylor z R).natTrailingDegree < (taylor z A).natTrailingDegree →
      D ≤ Drift.signedCap m (k+(taylor z R).natTrailingDegree+1)
        (rightPositive (taylor z A)) (rightPositive (taylor z R))) :
    Drift.weight site D k ≤
      Drift.productJump (taylor z A).natTrailingDegree (taylor z P).natTrailingDegree
        (rightPositive (taylor z A)) (rightPositive (taylor z P)) +
      ((taylor z R).natTrailingDegree : Int) +
      Drift.productJump (taylor z P).natTrailingDegree (taylor z R).natTrailingDegree
        (rightPositive (taylor z P)) (rightPositive (taylor z R)) := by
  apply Drift.pointwiseDrift site k m _ _ _ D _ _ _ hk hSize hOrder
  · exact derivativeLeading _ _ _ α hα hP hR (translateDerivative z α A P R hder)
  · exact hExit
  · exact hChild

end MixedLoewner.PolynomialDrift
