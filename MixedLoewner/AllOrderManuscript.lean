import MixedLoewner.PhysicalFittedComparisons
import MixedLoewner.PhysicalPrimitiveReduction
import MixedLoewner.ManuscriptTheoremStatement
import MixedLoewner.GeneralBranchEndpoint
import MixedLoewner.MeasuredNextPrimitive

/-! # The analytic mixed Loewner inequality in every positive order

The computation on an actual proper split starts with the measured first
primitive and uses the consecutive-cutoff calculation at each true primitive.
The induction on smaller crossing packets and the winding transfer then yield
the inequality for an arbitrary real-analytic potential. -/
noncomputable section
open Complex Polynomial Filter Finset
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets
open MeasuredChart Characteristic PolynomialSites RamifiedTrace

theorem all_order_physical_rows (d : ℕ) (_hd : 3≤d) : PhysicalPrimitiveRowsAtOrder d := by
  intro D v μ hv hw norm U p series _zero projected _isolated weight _proper L sg rank _large witness
  apply primitive_rows_of_adjacent_fits hv hw norm series.analyticAt projected weight rank witness
  intro k hk hL T J F P old
  dsimp only
  intro positive noDrift
  have step := CutoffFit.next_primitive k T J witness.1 witness.2.1 witness.2.2.1 hv hw series.analyticAt
    weight F P old (by simpa only [Nat.sub_sub] using positive) (by simpa only [Nat.sub_sub] using noDrift)
  obtain ⟨F',N,car,pol⟩ := step
  exact ⟨F',N,by simpa only [Nat.sub_sub] using pol,car⟩

end MixedLoewner.PuiseuxSheets

namespace MixedLoewner.Analytic

/-- Theorem (T) for all real-analytic inputs and every positive differential order. -/
theorem analytic_mixed_loewner : MixedIndexBound :=
  PuiseuxSheets.mixed_of_physical_primitive_rows PuiseuxSheets.all_order_physical_rows

/-- The local index of the actual mixed field on sufficiently small positive circles. -/
theorem mixed_loewner_index (d : ℕ) (hd : 1≤d) (U : ℂ→ℝ) (bs : List ℂ)
    (degree : bs.length=d) (hU : AnalyticAt ℝ U 0) (inside : ∀ b ∈ bs, ‖b‖<1)
    (isolated : IsolatedZero (mixed bs (asComplex U))) :
    ∃! i : ℤ, HasLocalIndex (mixed bs (asComplex U)) i ∧ -(d : ℤ) ≤ i :=
  mixed_index_lower_of_general analytic_mixed_loewner d hd U bs degree hU inside isolated

/-- The conjugate convention, with upper bound d for the local index. -/
theorem conjugate_mixed_loewner_index (d : ℕ) (hd : 1≤d) (U : ℂ→ℝ) (bs : List ℂ)
    (degree : bs.length=d) (hU : AnalyticAt ℝ U 0) (inside : ∀ b ∈ bs, ‖b‖<1)
    (isolated : IsolatedZero (positiveMixed bs (asComplex U))) :
    ∃! i : ℤ, HasLocalIndex (positiveMixed bs (asComplex U)) i ∧ i ≤ (d : ℤ) :=
  mixed_index_upper_of_general analytic_mixed_loewner d hd U bs degree hU inside isolated

end MixedLoewner.Analytic
