import MixedLoewner.PhysicalPrimitiveReduction
import MixedLoewner.SingleFactorSector

/-! # The branch-weighted endpoint including orders one and two -/
noncomputable section
open Complex Filter Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets
open Characteristic Analytic SlopeOperator

open private dirSet from MixedLoewner.CharacteristicWaves

theorem bounded_prepared_sector_one (Mmax : ℕ) : BoundedPreparedSectorCap 1 Mmax := by
  intro A c w hc hw perm hs bs len hi iso weight high small
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp len
  have univ : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  have cw : w 0=1 := by simpa [Fin.sum_univ_one] using hs
  have cs : A.cs=[c 0] := List.perm_singleton.mp (by simpa [univ] using perm)
  have ys : characteristicY c w (realInput A.input)=fun z=>fderiv ℝ (realInput A.input) z 1 := by
    funext z
    simp [characteristicY,Fin.sum_univ_one,dirSet,univ,cw,directions]
  rw [ys]
  exact single_factor_sector_bound A b (c 0) cs (by simpa [cs] using high) hi

/-- The index bound with both oriented branch contributions in all nonempty
orders, from the same remaining physical comparisons as the unweighted theorem. -/
theorem branches_of_physical_primitive_rows (rows : ∀ d, 3≤d → PhysicalPrimitiveRowsAtOrder d)
    {U : ℂ→ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ} (hp : HasFPowerSeriesAt U p 0)
    (b : ℂ) (bs : List ℂ) (hb : ∀ v∈b::bs, ‖v‖<1) (e : ℕ) (hm : bs.length≤e)
    (he : EffectiveDegree p (b::bs) (e+(b::bs).length)) (hi : IsolatedZero (mixed (b::bs) (asComplex U)))
    {k : ℤ} (hk : HasLocalIndex (mixed (b::bs) (asComplex U)) k)
    (r : ℝ→ℕ) (rr : RaySheetCounts U p (b::bs) e r) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ T : Finset ℝ,
      (∀ t, t∈T ↔ t∈Set.Ioo 0 Real.pi ∧ angularInput (p (e+(b::bs).length)) (t+s)=0) ∧
      ∑ t∈T, ((r (t+s):ℤ)+r (t+s+Real.pi)) ≤ 2*(k+((b::bs).length:ℤ)) := by
  let l := b::bs
  let M := e+l.length
  have cap : BoundedPreparedSectorCap l.length M := by
    by_cases one : l.length=1
    · exact one ▸ bounded_prepared_sector_one M
    by_cases two : l.length=2
    · exact two ▸ bounded_prepared_sector_two M
    have nonzero : 0<l.length := by simp [l]
    exact prepared_sector_of_primitive_continuation (by omega)
      (physical_primitive_continuation_from_chart (by omega) (rows _ (by omega))) M
  apply branch_index_of_prepared_sector hp b bs hb e hm he hi hk r rr M cap
  intro t
  let S := inputSlope (p M) (angle t)
  change S.rootMultiplicity 0≤M
  rw [←count_roots]
  exact ((Multiset.count_le_card 0 S.roots).trans S.card_roots').trans (natDegree_inputSlope_le _ _)

end MixedLoewner.PuiseuxSheets
