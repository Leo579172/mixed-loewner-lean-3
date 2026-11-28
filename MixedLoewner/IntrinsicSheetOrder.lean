import MixedLoewner.IntrinsicSheetOrderCore
import MixedLoewner.ShearRamification

/-! # Transverse multiplicities on an oriented tangent ray -/

noncomputable section
open Filter Complex Finset
open scoped Topology
namespace MixedLoewner.PuiseuxSheets

/-- At every real sheet tangent to the horizontal ray, the order in a line of
any fixed transverse slope is exactly the multiplicity of that sheet. -/
theorem GermPair.axis_oblique_orders (A : GermPair) (τ : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i ∈ A.P.system.realPacket 0 (A.P.e+1),
      let y := (A.P.system.sheets.get i (t:ℂ)).re
      RealOrderAt (fun v : ℝ => realInput A.input ⟨t^A.P.e+τ*(v-y),v⟩)
        (A.P.system.identicalSheets i).card y := by
  classical
  apply eventually_all.mpr
  intro i
  by_cases h : i ∈ A.P.system.realPacket 0 (A.P.e+1)
  · let g := fun t : ℝ => (A.P.system.sheets.get i (t:ℂ)).re
    let ratio := fun t : ℝ => deriv g t / ((A.P.e:ℝ)*t^(A.P.e-1))
    have lim : Tendsto ratio (𝓝[>] 0) (𝓝 0) :=
      A.P.sheet_slope_tendsto_zero i (mem_filter.mp h).1
    have avoid : ∀ᶠ t : ℝ in 𝓝[>] 0, 1-τ*ratio t ≠ 0 := by
      have near : Tendsto (fun t => 1-τ*ratio t) (𝓝[>] 0) (𝓝 1) := by
        simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (lim.const_mul τ)
      exact near.eventually_ne one_ne_zero
    filter_upwards [A.P.transverse_sheet_orders A.realInputGerm i (mem_filter.mp h).2 τ,
      avoid] with t order ok _
    exact order ok
  · exact Eventually.of_forall fun _ hh => (h hh).elim

end MixedLoewner.PuiseuxSheets
