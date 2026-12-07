import MixedLoewner.MainCoordinateDefinitions
import MixedLoewner.MainSheetDefinitions

/-! # Joint preparation and oriented-ray counts

Only definitions are imported. `GermPair` records actual input/output germs,
their convergent sheet factorizations and the stated directional-derivative
identity. Its existence and all count-invariance theorems live in proof files.
The proof-side count `axisRealCount` counts repeated real input sheets with
zero coefficients through the physical tangent order. The public Theorem B
uses `RealRayCount` from `MainBranchDefinitions`; the proof bridge identifies
the two counts. This file is not needed to read the public statements.
-/
noncomputable section
open Complex Filter Classical
open scoped Topology
namespace MixedLoewner.PuiseuxSheets

structure GermPair where
  input : ℂ × ℂ → ℂ
  output : ℂ × ℂ → ℂ
  P : PreparedGerm input
  Q : PreparedGerm output
  common : P.e = Q.e
  analyticInput : AnalyticAt ℂ input (0,0)
  analyticOutput : AnalyticAt ℂ output (0,0)
  realInputGerm : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), (input (embedPair z)).im = 0
  realOutputGerm : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), (output (embedPair z)).im = 0
  cs : List ℝ
  projection : Characteristic.directions (cs.map Characteristic.transDirection)
    (realInput input) =ᶠ[𝓝 0] realInput output

def GermPair.axisMass (A : GermPair) := (A.P.system.contactPacket 0 (A.P.e+1)).card

def GermPair.axisRealCount (A : GermPair) := (A.P.system.realPacket 0 (A.P.e+1)).card

end MixedLoewner.PuiseuxSheets
