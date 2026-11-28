import MixedLoewner.AxisAttachment
import MixedLoewner.SingleFactorRay

/-! The single-factor R1 estimate on an ordinary, unramified straight sector. -/
noncomputable section
open Filter Complex
open scoped Topology
namespace MixedLoewner.PuiseuxSheets

/-- On every sufficiently narrow fixed window centered on a high tangent,
the actual charge on all sufficiently small x=ρ slices is at most one
minus the multiplicity-weighted number of real input half-branches
tangent to that axis. The parameter ρ is the physical coordinate. -/
theorem single_factor_sector_bound (A : GermPair) (β : ℂ) (c : ℝ) (hc : A.cs=[c])
    (hm : 1 < A.axisMass)
    (hi : Analytic.IsolatedZero (Analytic.mixed [β] (Analytic.asComplex (realInput A.input)))) :
    ∃ R : ℝ, 0<R ∧ ∀ δ : ℝ, 0<δ → δ≤R → ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      Analytic.chartCharge (fun v : ℝ =>
        let w : ℂ := ⟨ρ,ρ*v⟩
        (⟨realInput A.output w, fderiv ℝ (realInput A.input) w 1⟩:ℂ)) δ ≤
        1-(A.axisRealCount:ℤ) := by
  let Y := fun z => fderiv ℝ (realInput A.input) z 1
  have hm' : A.cs.length < A.axisMass := by simpa [hc] using hm
  let x := A.axisNode hm'
  obtain ⟨R,hR,hcharge⟩ := axis_sector_charge A hm' Y
  refine ⟨R,hR,fun δ hδ hδ' => ?_⟩
  apply eventually_of_power A.P.positive
  filter_upwards [hcharge δ hδ hδ',single_factor_high_ray A x β c hc hi] with t h hle
  exact h.le.trans hle

end MixedLoewner.PuiseuxSheets
