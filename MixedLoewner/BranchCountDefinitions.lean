import MixedLoewner.AxisAttachment
import MixedLoewner.PreparedTangentShear
import MixedLoewner.CharacteristicSectorTransfer
import MixedLoewner.HomogeneousAngularAction

/-! # Multiplicity-weighted branch counts on an oriented tangent ray

The branch refinement uses real sheet counts of the effective input. The
first predicate records the prepared counts needed at high tangencies.
The second requires an actual input preparation on every ray.
-/
noncomputable section

open Complex Filter Set Polynomial
open scoped Topology BigOperators

namespace MixedLoewner.Characteristic

open Analytic SlopeOperator PuiseuxSheets

/-- The data used to read a genuine input sheet count. All equalities
refer to the rotated input before the shear and its characteristic projection. -/
structure TangentSheetPreparation (F : ℂ→ℝ) {d : ℕ} (c : Fin d→ℝ) (m : ℕ) where
  shear : ℝ
  pair : GermPair
  nodes_eq : pair.cs = Finset.univ.toList.map (fun i=>c i+shear)
  input_eq : realInput pair.input =ᶠ[𝓝 0] F ∘ tangentShear shear
  projection_eq : realInput pair.output =ᶠ[𝓝 0] characteristicH c F ∘ tangentShear shear
  mass_eq : pair.axisMass=m

/-- A choice of per-ray real counts. Low tangents can use their full
multiplicity, or any smaller count. At a high tangent the count is the
multiplicity-weighted cardinality of a prepared real Puiseux packet of
the effective input. -/
def RaySheetCounts (U : ℂ→ℝ) (p : FormalMultilinearSeries ℝ ℂ ℝ)
    (l : List ℂ) (e : ℕ) (r : ℝ→ℕ) : Prop :=
  ∀ t, let m := (inputSlope (p (e+l.length)) (angle t)).rootMultiplicity 0
       r t≤m ∧ (l.length<m →
         ∃ (D : CharacteristicData (fun i=>cayley ((rotateFactors (angle t) l).get i)))
           (P : TangentSheetPreparation (rotInput (angle t) (U-p.partialSum (e+l.length))) D.c m),
           P.pair.P.system.chartWeight 0 P.pair.P.e=P.pair.P.e*(e+l.length) ∧ P.pair.axisRealCount=r t)

/-- On every half-ray the count comes from actual real sheets of a transverse
preparation of the normalized input. On a high ray, the same count also
comes from the preparation paired with the characteristic projection. -/
def ActualRayBranches (U : ℂ→ℝ) (p : FormalMultilinearSeries ℝ ℂ ℝ)
    (l : List ℂ) (e : ℕ) (r : ℝ→ℕ) : Prop :=
  RaySheetCounts U p l e r ∧ ∀ t, ∃ (τ : ℝ) (A : GermPair),
    realInput A.input =ᶠ[𝓝 0] rotInput (angle t) (U-p.partialSum (e+l.length)) ∘ tangentShear τ ∧
    A.axisMass=(inputSlope (p (e+l.length)) (angle t)).rootMultiplicity 0 ∧ A.axisRealCount=r t

end MixedLoewner.Characteristic
