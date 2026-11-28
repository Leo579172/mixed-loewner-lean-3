import MixedLoewner.GradientTransfer
import MixedLoewner.GradientPolynomialSign

/-! # The mixed index bound for one arbitrary admissible factor

The input can have infinitely many nonzero Taylor terms. The critical-sign
theorem on finite jets, the index-preserving truncation and the circle
argument are applied here to the original local index. -/
noncomputable section
open Complex
namespace MixedLoewner.Analytic

theorem single_factor_index_bound {u : ℂ → ℝ} (hu : AnalyticAt ℝ u 0)
    {β : ℂ} (hb : ‖β‖ < 1) (hi : IsolatedZero (mixed [β] (asComplex u))) :
    ∃ k : ℤ, HasLocalIndex (mixed [β] (asComplex u)) k ∧ -1 ≤ k :=
  Gradient.single_factor_of_polynomial_criticalSign Gradient.polynomial_critical_sign hu hb hi

theorem single_factor_index_ge {u : ℂ → ℝ} (hu : AnalyticAt ℝ u 0)
    {β : ℂ} (hb : ‖β‖ < 1) (hi : IsolatedZero (mixed [β] (asComplex u)))
    {k : ℤ} (hk : HasLocalIndex (mixed [β] (asComplex u)) k) : -1 ≤ k := by
  obtain ⟨j,hj,bound⟩ := single_factor_index_bound hu hb hi
  exact (localIndex_unique hj hk) ▸ bound

/-- The original list formulation for all lists of length one. -/
theorem mixed_bound_of_length_one {u : ℂ → ℝ} (hu : AnalyticAt ℝ u 0) {bs : List ℂ}
    (hl : bs.length = 1) (hb : ∀ β ∈ bs, ‖β‖ < 1)
    (hi : IsolatedZero (mixed bs (asComplex u))) :
    ∃ k : ℤ, HasLocalIndex (mixed bs (asComplex u)) k ∧ -(bs.length:ℤ) ≤ k := by
  obtain ⟨β,rfl⟩ := List.length_eq_one_iff.mp hl
  simpa using single_factor_index_bound hu (hb β (by simp)) hi

end MixedLoewner.Analytic
