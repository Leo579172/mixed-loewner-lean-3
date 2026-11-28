import MixedLoewner.TerminalWaveSparseExit
import MixedLoewner.BoundedTangentTransfer

/-! # Order three with no tangent of multiplicity eight or higher -/
noncomputable section
open Complex Filter Set Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.Characteristic
open Analytic SlopeOperator PuiseuxSheets Crossings

private theorem prepared_three_seven : BoundedPreparedSectorCap 3 7 := by
  intro A c w hc hw perm hs bs hlen hi iso weight high upper
  exact sector_bound_of_mass_add_four A (by decide : 1<3) c w hc hw perm hs bs hlen hi iso weight high upper

/-- The analytic order-three inequality holds if every line in the
first effective input has multiplicity at most seven. -/
theorem mixed_order_three_of_tangent_multiplicity_le_seven {U : ℂ→ℝ}
    {p : FormalMultilinearSeries ℝ ℂ ℝ} (hp : HasFPowerSeriesAt U p 0) (b c v : ℂ)
    (hb : ∀ x∈[b,c,v], ‖x‖<1) (e : ℕ) (he : EffectiveDegree p [b,c,v] (e+3))
    (hi : IsolatedZero (mixed [b,c,v] (asComplex U)))
    (tangent : ∀ t : ℝ, (inputSlope (p (e+3)) (angle t)).rootMultiplicity 0≤7) :
    ∃ k : ℤ, HasLocalIndex (mixed [b,c,v] (asComplex U)) k ∧ -3≤k :=
  mixed_bound_of_bounded_prepared_sector hp b [c,v] hb e he hi prepared_three_seven tangent

/-- In particular the sharp order-three bound holds whenever the first
effective Taylor term of the real input has degree at most seven. -/
theorem mixed_order_three_of_effective_degree_le_seven {U : ℂ→ℝ}
    {p : FormalMultilinearSeries ℝ ℂ ℝ} (hp : HasFPowerSeriesAt U p 0) (b c v : ℂ)
    (hb : ∀ x∈[b,c,v], ‖x‖<1) {M : ℕ} (he : EffectiveDegree p [b,c,v] M) (small : M≤7)
    (hi : IsolatedZero (mixed [b,c,v] (asComplex U))) :
    ∃ k : ℤ, HasLocalIndex (mixed [b,c,v] (asComplex U)) k ∧ -3≤k := by
  obtain ⟨L,⟨first,above⟩,_⟩ := exists_unique_effectiveDegree hp [b,c,v] hi
  have eq := effectiveDegree_unique first he
  let e := M-3
  have hm : e+[b,c,v].length=M := by change 3<L at above; dsimp [e]; change M-3+3=M; omega
  exact mixed_bound_of_bounded_effective_input hp b [c,v] hb e (hm.symm ▸ he) hi prepared_three_seven (hm.symm ▸ small)

end MixedLoewner.Characteristic
