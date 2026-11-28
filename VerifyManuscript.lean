import MixedLoewner.MainProofs
import MixedLoewner.PolynomialBranchUniqueness
import MixedLoewner.BranchNumberParity

open MixedLoewner.Analytic

#print MixedLoewner.TheoremA
#check MixedLoewner.MainTheorems.theoremA
#print axioms MixedLoewner.MainTheorems.theoremA

#print MixedLoewner.TheoremB
#check MixedLoewner.MainTheorems.theoremB
#print axioms MixedLoewner.MainTheorems.theoremB

#check MixedLoewner.existsUnique_effectiveInput
#print axioms MixedLoewner.existsUnique_effectiveInput
#check MixedLoewner.HasEffectiveInput.analyticAt_and_mixed_eq
#check MixedLoewner.branchNumber_congr_germ
#check MixedLoewner.branchNumber_eq_zero_of_isolatedZero
#print axioms MixedLoewner.branchNumber_eq_zero_of_isolatedZero

#check MixedLoewner.Characteristic.axisRealCount_eq_of_sheared_germs
#print axioms MixedLoewner.Characteristic.axisRealCount_eq_of_sheared_germs
#check MixedLoewner.existsUnique_realRayCount
#print axioms MixedLoewner.existsUnique_realRayCount
#check MixedLoewner.HasRealRayCount.unique
#print axioms MixedLoewner.HasRealRayCount.unique
#check MixedLoewner.totalRealHalfBranches_eq_of_preparation
#print axioms MixedLoewner.totalRealHalfBranches_eq_of_preparation
#check MixedLoewner.branchNumber_eq_nat_of_effectiveInput
#print axioms MixedLoewner.branchNumber_eq_nat_of_effectiveInput
#check MixedLoewner.HasEffectiveHalfBranchCount.unique
#print axioms MixedLoewner.HasEffectiveHalfBranchCount.unique

example : MixedIndexBound := analytic_mixed_loewner
example : PureIndexBound := pure_of_mixed analytic_mixed_loewner

example (d : ℕ) (hd : 1 ≤ d) (U : ℂ → ℝ) (bs : List ℂ)
    (deg : bs.length = d) (hU : AnalyticAt ℝ U 0)
    (admissible : ∀ β ∈ bs, ‖β‖ < 1) (isolated : IsolatedZero (mixed bs (asComplex U))) :
    ∃! i : ℤ, HasLocalIndex (mixed bs (asComplex U)) i ∧ -(d : ℤ) ≤ i :=
  mixed_loewner_index d hd U bs deg hU admissible isolated

#check @mixed_loewner_index
#check @conjugate_mixed_loewner_index
#check @MixedLoewner.Characteristic.all_order_branch_index
#print axioms analytic_mixed_loewner
#print axioms mixed_loewner_index
#print axioms conjugate_mixed_loewner_index
#print axioms MixedLoewner.Characteristic.all_order_branch_index

open MixedLoewner.MainTheorems

#print MixedLoewner.AnalyticPureBound
#check pure_analytic
#print axioms pure_analytic

#print MixedLoewner.AnalyticMixedBound
#check mixed_analytic
#print axioms mixed_analytic

#print MixedLoewner.PolynomialBranchBound
#check polynomial_branches
#print axioms polynomial_branches

#print MixedLoewner.Analytic.HomogeneousPolynomialIndexBound
#check homogeneous_polynomial
#print axioms homogeneous_polynomial
