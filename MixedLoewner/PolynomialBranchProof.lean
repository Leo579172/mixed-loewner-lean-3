import MixedLoewner.MainStatements
import MixedLoewner.AllOrderBranches
import MixedLoewner.AnalyticBranchSupport

/-! # Proof of the polynomial half-branch bound via the all-orders analytic theorem -/

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace MixedLoewner
open Analytic Characteristic SlopeOperator

/-- The polynomial theorem uses the existing all-orders proof for every operator
order and every Taylor series representing the polynomial. -/
theorem polynomialBranchBound : PolynomialBranchBound := by
  intro P b bs M
  dsimp only
  intro hb hM deg isolated
  obtain ⟨p, hp, he⟩ := hM
  obtain ⟨k, hk, ⟨r, hr⟩, bound⟩ := all_order_branch_index hp b bs hb he deg isolated
  refine ⟨k, hk, ?_, ?_⟩
  · obtain ⟨T, hT, _⟩ := fixed_angle_bound _ (effective_input_angle_ne_zero he) r _ (bound r hr)
    exact ⟨_, p, r, T, hp, he, hr, hT, rfl⟩
  · intro h count
    obtain ⟨q, r', T, hq, eq, hr', hT, rfl⟩ := count
    obtain ⟨k', hk', _, bound'⟩ := all_order_branch_index hq b bs hb eq deg isolated
    obtain ⟨T', hT', estimate⟩ :=
      fixed_angle_bound _ (effective_input_angle_ne_zero eq) r' _ (bound' r' hr')
    have same : T = T' := Finset.ext fun t => (hT t).trans (hT' t).symm
    rw [← same, localIndex_unique hk' hk] at estimate
    simpa only [Nat.cast_sum, Nat.cast_add] using estimate

end MixedLoewner
