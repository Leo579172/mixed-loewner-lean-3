import MixedLoewner.AdditionalStatements
import MixedLoewner.BranchNumberUniqueness
import MixedLoewner.AllOrderBranches

/-! # Theorem B for real analytic functions of two real variables -/

noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace MixedLoewner
open Analytic Characteristic SlopeOperator

/-- The all-orders analytic half-branch estimate, with the manuscript's normalization
b(F) equal to one half of the total multiplicity of the oriented real branches. -/
theorem analyticBranchBound : TheoremBHighDegree := by
  intro d hd U ops order _hU inside isolated n F effective threshold
  obtain ⟨p, hp, he, rfl⟩ := effective
  cases ops with
  | nil => simp at order; omega
  | cons β bs =>
    subst d
    let ops := β :: bs
    let F := effectiveInput U p n
    obtain ⟨k, hk, ⟨r, hr⟩, estimate⟩ := all_order_branch_index hp β bs inside he threshold isolated
    obtain ⟨T, hT, bound⟩ := fixed_angle_bound _ (effective_input_angle_ne_zero he) r _ (estimate r hr)
    have total : totalRealHalfBranches F ≤ 2 * (k + (ops.length : ℤ)) := by
      rw [totalRealHalfBranches_eq_of_preparation he hr T hT]
      exact bound
    have rat : (totalRealHalfBranches F : ℚ) ≤ 2 * ((k : ℚ) + (ops.length : ℚ)) := by exact_mod_cast total
    refine ⟨k, ⟨hk, ?_⟩, fun _ h => localIndex_unique h.1 hk⟩
    change (totalRealHalfBranches F : ℚ) / 2 - (ops.length : ℚ) ≤ k
    linarith

end MixedLoewner
