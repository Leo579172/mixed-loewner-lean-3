import MixedLoewner.EffectiveDegree
import MixedLoewner.MainPolynomialDefinitions
import Mathlib.Analysis.Analytic.Uniqueness

/-! # Independence of the effective input from its Taylor representation

A real power series on the plane has uniquely determined homogeneous
polynomials on the diagonal. This suffices to identify the first term
surviving the operator and the entire finite Taylor polynomial removed
in forming the effective input.
-/

namespace MixedLoewner.Analytic

variable {U : ℂ → ℝ} {p q : FormalMultilinearSeries ℝ ℂ ℝ}

/-- Two Taylor representations of the same germ have the same homogeneous
polynomial in every degree. -/
theorem taylor_diagonal_eq (hp : HasFPowerSeriesAt U p 0)
    (hq : HasFPowerSeriesAt U q 0) (n : ℕ) (z : ℂ) :
    p n (fun _ => z) = q n (fun _ => z) := by
  have h : HasFPowerSeriesAt 0 (p - q) 0 := by
    simpa only [sub_self] using hp.sub hq
  exact sub_eq_zero.mp (h.apply_eq_zero n z)

/-- The Taylor polynomial discarded at any cutoff is independent of the
representative, including its multilinear presentation. -/
theorem taylor_partialSum_eq (hp : HasFPowerSeriesAt U p 0)
    (hq : HasFPowerSeriesAt U q 0) (n : ℕ) : p.partialSum n = q.partialSum n := by
  funext z
  exact Finset.sum_congr rfl (fun j _ => taylor_diagonal_eq hp hq j z)

/-- The intrinsic homogeneous terms determine the effective degree for each
fixed mixed operator. -/
theorem effectiveDegree_iff_of_series (hp : HasFPowerSeriesAt U p 0)
    (hq : HasFPowerSeriesAt U q 0) (bs : List ℂ) (n : ℕ) :
    EffectiveDegree p bs n ↔ EffectiveDegree q bs n := by
  have h (j : ℕ) : (fun z : ℂ => p j (fun _ => z)) = (fun z : ℂ => q j (fun _ => z)) :=
    funext (taylor_diagonal_eq hp hq j)
  simp only [EffectiveDegree, h]

/-- Any choices of Taylor representation and effective degree give the same cutoff. -/
theorem effectiveDegree_unique_of_series (hp : HasFPowerSeriesAt U p 0)
    (hq : HasFPowerSeriesAt U q 0) {bs : List ℂ} {n m : ℕ}
    (hn : EffectiveDegree p bs n) (hm : EffectiveDegree q bs m) : n = m :=
  effectiveDegree_unique ((effectiveDegree_iff_of_series hp hq bs n).mp hn) hm

end MixedLoewner.Analytic
