import MixedLoewner.AnalyticBranchBound
import MixedLoewner.EffectiveInputUniqueness

/-! # Degree reduction for the updated Theorem B

The target `TheoremBBranchNumber` has no degree cutoff. This module proves the
reduction to `d < n < 2*d-1`, proves the complete statement at orders 1 and 2,
and gives a sufficient branch-count condition in every effective degree.

`TheoremBLowDegree` names the low-degree subcase used by the reduction.
AllDegreeFinalReduction and AllDegreeHomogeneousEstimate supply its proof;
Proofs assembles the unrestricted public theorem.
-/

namespace MixedLoewner
open Analytic

/-- The low-degree range of Theorem B. All other hypotheses are unchanged. -/
def TheoremBLowDegree : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (U : ℂ → ℝ) (bs : List ℂ), bs.length = d →
    AnalyticAt ℝ U 0 → (∀ β ∈ bs, ‖β‖ < 1) →
    IsolatedZero (mixed bs (asComplex U)) →
    ∀ (n : ℕ) (Ueff : ℂ → ℝ), HasEffectiveInput U bs n Ueff →
    d < n → n < 2 * d - 1 →
    ∃! k : ℤ, HasLocalIndex (mixed bs (asComplex U)) k ∧
      branchNumber Ueff - (d : ℚ) ≤ (k : ℚ)

/-- Isolation makes every effective degree strictly greater than the order. -/
theorem HasEffectiveInput.order_lt {U F : ℂ → ℝ} {bs : List ℂ} {n : ℕ}
    (h : HasEffectiveInput U bs n F)
    (hi : IsolatedZero (mixed bs (asComplex U))) : bs.length < n := by
  obtain ⟨p, hp, he, _⟩ := h
  obtain ⟨m, ⟨hm, hlt⟩, _⟩ := exists_unique_effectiveDegree hp bs hi
  have eq := effectiveDegree_unique he hm
  omega

/-- Combining the high-degree and low-degree proofs gives Theorem B. -/
theorem theoremB_of_low_degree (low : TheoremBLowDegree) : TheoremBBranchNumber := by
  intro d hd U bs order ha inside isolated n F effective
  by_cases high : 2 * d - 1 ≤ n
  · exact analyticBranchBound d hd U bs order ha inside isolated n F effective high
  · have dn : d < n := order ▸ effective.order_lt isolated
    exact low d hd U bs order ha inside isolated n F effective dn (by omega)

/-- The updated Theorem B holds in full at orders one and two, since the
low-degree interval is empty there. -/
theorem theoremB_order_le_two (d : ℕ) (hd : 1 ≤ d) (hd2 : d ≤ 2)
    (U : ℂ → ℝ) (bs : List ℂ) (order : bs.length = d)
    (ha : AnalyticAt ℝ U 0) (inside : ∀ β ∈ bs, ‖β‖ < 1)
    (isolated : IsolatedZero (mixed bs (asComplex U)))
    (n : ℕ) (F : ℂ → ℝ) (effective : HasEffectiveInput U bs n F) :
    ∃! k : ℤ, HasLocalIndex (mixed bs (asComplex U)) k ∧
      branchNumber F - (d : ℚ) ≤ (k : ℚ) := by
  have dn : d < n := order ▸ effective.order_lt isolated
  exact analyticBranchBound d hd U bs order ha inside isolated n F effective (by omega)

/-- A directly verified sufficient condition in arbitrary effective degree.
The two-sided index estimate by output order already proves B whenever
b(Ueff) ≤ 2*d-n. The cast is taken before subtraction. -/
theorem theoremB_of_branch_bound (d : ℕ) (_hd : 1 ≤ d)
    (U : ℂ → ℝ) (bs : List ℂ) (order : bs.length = d)
    (ha : AnalyticAt ℝ U 0) (_inside : ∀ β ∈ bs, ‖β‖ < 1)
    (isolated : IsolatedZero (mixed bs (asComplex U)))
    (n : ℕ) (F : ℂ → ℝ) (effective : HasEffectiveInput U bs n F)
    (small : branchNumber F ≤ 2 * (d : ℚ) - (n : ℚ)) :
    ∃! k : ℤ, HasLocalIndex (mixed bs (asComplex U)) k ∧
      branchNumber F - (d : ℚ) ≤ (k : ℚ) := by
  obtain ⟨p, hp, he, _⟩ := effective
  obtain ⟨k, hk, _⟩ := exists_unique_mixed_localIndex ha bs isolated
  have lower := (index_bounds_by_effective_degree hp he isolated hk).1
  have dn : d ≤ n := order ▸ (effectiveDegree_output_order he).1
  rw [order] at lower
  have castdiff : (↑(n - d) : ℚ) = (n : ℚ) - (d : ℚ) := Nat.cast_sub dn
  have lowerQ : -(↑(n - d) : ℚ) ≤ (k : ℚ) := by exact_mod_cast lower
  rw [castdiff] at lowerQ
  exact ⟨k, ⟨hk, by linarith⟩, fun _ hj => localIndex_unique hj.1 hk⟩

end MixedLoewner
