import MixedLoewner.AllOrderManuscript
import MixedLoewner.ActualRayBranches

/-! # The branch-weighted analytic index theorem of Section 6 -/
noncomputable section
open Complex Filter
open scoped Topology BigOperators
namespace MixedLoewner.Characteristic
open PuiseuxSheets Analytic SlopeOperator

/-- Every nonempty admissible product acting on a real analytic input with an
isolated output zero satisfies the honest branch-weighted estimate when the
first effective degree is at least 2d-1. All counts are multiplicity-weighted
real Puiseux sheets of the input after removing the killed initial Taylor
terms. The count family exists, and the bound holds for every such family. -/
theorem all_order_branch_index
    {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ} (hp : HasFPowerSeriesAt U p 0)
    (b : ℂ) (bs : List ℂ) (hb : ∀ v∈b::bs, ‖v‖<1)
    {M : ℕ} (he : EffectiveDegree p (b::bs) M) (deg : 2*(b::bs).length-1≤M)
    (hi : IsolatedZero (mixed (b::bs) (asComplex U))) :
    let d := (b::bs).length
    ∃ k : ℤ, HasLocalIndex (mixed (b::bs) (asComplex U)) k ∧
      (∃ r, ActualRayBranches U p (b::bs) (M-d) r) ∧
      ∀ r, ActualRayBranches U p (b::bs) (M-d) r → ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ T : Finset ℝ,
        (∀ t, t∈T ↔ t∈Set.Ioo 0 Real.pi ∧ angularInput (p M) (t+s)=0) ∧
        ∑ t∈T, ((r (t+s):ℤ)+r (t+s+Real.pi)) ≤ 2*(k+(d:ℤ)) :=
  branch_index_of_effective_degree PuiseuxSheets.all_order_physical_rows hp b bs hb he deg hi

end MixedLoewner.Characteristic
