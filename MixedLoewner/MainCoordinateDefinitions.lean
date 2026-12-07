import MixedLoewner.MainDefinitions

/-! # Coordinates used in the main-statement branch definition

This file contains definitions only. It imports no project proof module.
The declarations were moved unchanged from the coordinate/projection proof
files, so their original namespaces and definitional behavior are preserved.
-/
noncomputable section
open Complex Filter
open scoped Topology

namespace MixedLoewner.Characteristic

/-- Iterated real directional derivatives, with the list head acting last. -/
def directions : List ℂ → (ℂ → ℝ) → ℂ → ℝ
  | [], F => F
  | v::vs, F => fun z => fderiv ℝ (directions vs F) z v

/-- Direction of the characteristic factor ∂y − c ∂x. -/
def transDirection (c : ℝ) : ℂ := -(c:ℂ)+I

/-- The determinant-one transverse shear (x,y) ↦ (x+τy,y). -/
def tangentShear (τ : ℝ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.id ℝ ℂ + τ • (ofRealCLM.comp imCLM)

/-- Pullback of a real input by complex multiplication. -/
def rotInput (u : ℂ) (U : ℂ→ℝ) (z : ℂ) := U (u*z)

end MixedLoewner.Characteristic

namespace MixedLoewner.PuiseuxSheets

/-- Embed the real Cartesian plane in the complexified coordinate plane. -/
def embedPair (z : ℝ × ℝ) : ℂ × ℂ := ((z.1 : ℂ), (z.2 : ℂ))

/-- Real Cartesian restriction of a complexified germ. -/
def realInput (F : ℂ × ℂ → ℂ) (w : ℂ) : ℝ := (F ((w.re : ℂ),(w.im : ℂ))).re

end MixedLoewner.PuiseuxSheets

namespace MixedLoewner.SlopeOperator

/-- A real angle in its positively oriented unit-circle parameter. -/
def angle (θ : ℝ) : ℂ := ⟨Real.cos θ,Real.sin θ⟩

end MixedLoewner.SlopeOperator
