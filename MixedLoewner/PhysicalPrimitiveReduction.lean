import MixedLoewner.PhysicalPrimitiveEndpoint
import MixedLoewner.PreparedTaylorCutoff
import MixedLoewner.MeasuredWeightGrowth

/-! # A single chart-level target for the manuscript's primitive comparisons -/
noncomputable section
open Complex Filter Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets
open Characteristic PolynomialSites Crossings RamifiedTrace Analytic

/-- The physical input data at a proper splitting chart, with all analytic
regularity and the required vanishing/weight bounds already available. -/
def PhysicalPrimitiveRowsAtOrder (d : ℕ) : Prop :=
  ∀ (D : MeasuredChart) (c w : Fin d→ℝ), Function.Injective c → (∀ i,0<w i) → (∑ i,w i=1) →
    ∀ (U : ℂ→ℝ) (p : FormalMultilinearSeries ℝ ℂ ℝ), HasFPowerSeriesAt U p 0 →
    (∀ j<2*d-1, p j=0) → (characteristicH c U =ᶠ[𝓝 0] realInput D.F) →
    (∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput D.F z=0 → characteristicY c w U z≠0) →
    D.P.e*(d-1)≤D.K → D.ProperSplit → ∀ L sg, 0<L → L<D.oddCount →
    MeasuredChart.PhysicalCutoffWitness c w U D L sg → D.PrimitiveRows c w U L sg

theorem physical_primitive_continuation_from_chart {d : ℕ} (hd : 1<d)
    (allRows : PhysicalPrimitiveRowsAtOrder d) : PhysicalPrimitiveContinuation d := by
  intro A c w hc hw perm hs bs len hi iso weight high x reach i a exit many E path proper L sg rank large wit
  obtain ⟨p,hp,zero⟩ := A.input_series_of_initial_weight (2*d-1) weight
  have hl : A.cs.length=d := by simpa [Finset.length_toList] using perm.length_eq
  have enough := x.issued_descendant_weight hl (x.rankOne_parent_weight A hd hl weight) a path
  have ef := (MeasuredChart.descendant_center_data path).2.1
  change E.F=A.output at ef
  have proj : characteristicH c (realInput A.input) =ᶠ[𝓝 0] realInput A.output := by
    have hh := directions_perm hp.analyticAt (perm.map transDirection)
    apply EventuallyEq.trans _ A.projection
    simpa only [List.map_map,Function.comp_def] using hh.symm
  exact allRows E c w hc hw hs (realInput A.input) p hp zero (ef ▸ proj) (ef ▸ iso) enough proper L sg rank large wit

/-- All differential orders, with the local target expressed only in the
terms needed on the splitting chart where the initial primitive survives. -/
theorem mixed_of_physical_primitive_rows
    (rows : ∀ d, 3≤d → PhysicalPrimitiveRowsAtOrder d) : MixedIndexBound :=
  mixedIndexBound_of_primitive_continuation
    (fun d hd=>physical_primitive_continuation_from_chart (by omega) (rows d hd))

end MixedLoewner.PuiseuxSheets
