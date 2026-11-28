import MixedLoewner.MainStatements
import MixedLoewner.AnalyticBranchBound
import MixedLoewner.EffectiveInputUniqueness
import MixedLoewner.AllOrderManuscript
import MixedLoewner.PolynomialBranchProof
import MixedLoewner.MainPolynomialProof

/-! # Proofs of the main Loewner inequalities

Each theorem below has as its type the corresponding proposition in
`MainStatements`. Follow the declaration used in its proof to read the argument.
-/

namespace MixedLoewner.MainTheorems
open Analytic

/-- Theorem A of the manuscript, in every positive order. -/
theorem theoremA : TheoremA := mixed_loewner_index

/-- Theorem B of the manuscript, in every positive order. -/
theorem theoremB : TheoremB := analyticBranchBound

/-- The pure analytic inequality follows from the mixed theorem by conjugation. -/
theorem pure_analytic : AnalyticPureBound := by
  intro d hd U hU isolated
  obtain ⟨k, idx, bound⟩ := pure_of_mixed analytic_mixed_loewner U d hU hd isolated
  exact ⟨k, ⟨idx, bound⟩, fun _ hj => localIndex_unique hj.1 idx⟩

/-- The mixed analytic inequality for all positive orders. -/
theorem mixed_analytic : AnalyticMixedBound := mixed_loewner_index

/-- The half-branch refinement for real bivariate polynomials. -/
theorem polynomial_branches : PolynomialBranchBound := polynomialBranchBound

/-- The zero-line multiplicity refinement for homogeneous real polynomials. -/
theorem homogeneous_polynomial : HomogeneousPolynomialIndexBound :=
  homogeneous_polynomial_index_bound

end MixedLoewner.MainTheorems
