import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

/-!
# The positive coefficient in the mixed-trace inversion

The input consists of distinct real characteristic nodes and strictly positive
real weights.  The weighted polynomial form is positive definite on degrees
below the number of nodes.  For a monic polynomial orthogonal to all lower
degrees, the monomial test in its own degree gives precisely that positive
squared norm.  Multiplication by the falling factorial of the trace exponent
preserves its strict sign in the normalized range of (M2).

`degree`, rather than `natDegree`, is used to specify lower-degree test
polynomials, so that the zero polynomial is included even at rank zero.
-/

open Polynomial
open scoped BigOperators Polynomial

namespace MixedLoewner.Moments

variable {ι : Type*} [Fintype ι]

/-- The finite discrete polynomial pairing on real characteristic nodes. -/
noncomputable def weightedPair (nodes weight : ι → ℝ) (p q : ℝ[X]) : ℝ :=
  ∑ i, weight i * (p.eval (nodes i) * q.eval (nodes i))

theorem weightedPair_sub_right (nodes weight : ι → ℝ) (p q r : ℝ[X]) :
    weightedPair nodes weight p (q - r) =
      weightedPair nodes weight p q - weightedPair nodes weight p r := by
  simp only [weightedPair, eval_sub, mul_sub, Finset.sum_sub_distrib]

/-- No nonzero polynomial of degree less than the node count can have zero
weighted squared norm. Distinctness is expressed on the nodes themselves. -/
theorem squared_norm_pos (nodes weight : ι → ℝ) (distinct : Function.Injective nodes)
    (positive : ∀ i, 0 < weight i) (p : ℝ[X]) (hp : p ≠ 0)
    (degreeBound : p.natDegree < Fintype.card ι) :
    0 < weightedPair nodes weight p p := by
  classical
  have hex : ∃ i, p.eval (nodes i) ≠ 0 := by
    by_contra h
    apply hp
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero p distinct _ degreeBound
    intro i
    by_contra hi
    exact h ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos' (fun j _ => mul_nonneg (positive j).le (mul_self_nonneg _))
    ⟨i, Finset.mem_univ i, mul_pos (positive i) (mul_self_pos.mpr hi)⟩

def OrthogonalBelow (nodes weight : ι → ℝ) (p : ℝ[X]) : Prop :=
  ∀ q : ℝ[X], q.degree < p.degree → weightedPair nodes weight p q = 0

/-- Monicity cancels the top coefficient of `X^r - p`; testing this
lower-degree difference proves the exact moment identity. -/
theorem monic_moment_eq_squared_norm (nodes weight : ι → ℝ) (p : ℝ[X])
    (monic : p.Monic) (orth : OrthogonalBelow nodes weight p) :
    weightedPair nodes weight p (X ^ p.natDegree) = weightedPair nodes weight p p := by
  have eqDeg : (X ^ p.natDegree : ℝ[X]).degree = p.degree := by
    rw [degree_X_pow, degree_eq_natDegree monic.ne_zero]
  have eqTop : (X ^ p.natDegree : ℝ[X]).leadingCoeff = p.leadingCoeff := by
    rw [leadingCoeff_X_pow, monic.leadingCoeff]
  have lower := degree_sub_lt eqDeg (pow_ne_zero _ X_ne_zero) eqTop
  have h := orth (X ^ p.natDegree - p) (lt_of_lt_of_eq lower eqDeg)
  rw [weightedPair_sub_right] at h
  exact sub_eq_zero.mp h

theorem monic_moment_pos (nodes weight : ι → ℝ) (distinct : Function.Injective nodes)
    (positive : ∀ i, 0 < weight i) (p : ℝ[X]) (monic : p.Monic)
    (orth : OrthogonalBelow nodes weight p) (degreeBound : p.natDegree < Fintype.card ι) :
    0 < weightedPair nodes weight p (X ^ p.natDegree) := by
  rw [monic_moment_eq_squared_norm nodes weight p monic orth]
  exact squared_norm_pos nodes weight distinct positive p monic.ne_zero degreeBound

/-- A falling factorial with real initial value; the empty product is one. -/
noncomputable def fallingFactor (σ : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (σ - (j : ℝ))

theorem fallingFactor_pos {σ : ℝ} {n : ℕ} (exponent : (n : ℝ) ≤ σ) :
    0 < fallingFactor σ n := by
  apply Finset.prod_pos
  intro j hj
  have h : (j : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (Finset.mem_range.mp hj)
  exact sub_pos.mpr (lt_of_lt_of_le h exponent)

/-- The sign-preserving multiplier in (M2), separated from the analytical
identification of the coefficient as a trace. -/
theorem mixed_trace_multiplier_pos (nodes weight : ι → ℝ) (distinct : Function.Injective nodes)
    (positive : ∀ i, 0 < weight i) (p : ℝ[X]) (monic : p.Monic)
    (orth : OrthogonalBelow nodes weight p) (degreeBound : p.natDegree < Fintype.card ι)
    (σ : ℝ) (exponent : ((2 * p.natDegree + 1 : ℕ) : ℝ) ≤ σ) :
    0 < weightedPair nodes weight p (X ^ p.natDegree) * fallingFactor σ (2 * p.natDegree + 1) :=
  mul_pos (monic_moment_pos nodes weight distinct positive p monic orth degreeBound)
    (fallingFactor_pos exponent)

end MixedLoewner.Moments
