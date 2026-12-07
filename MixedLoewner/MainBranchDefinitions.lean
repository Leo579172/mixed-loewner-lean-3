import MixedLoewner.MainDefinitions
import MixedLoewner.MainCoordinateDefinitions
import MixedLoewner.MainSheetDefinitions

/-! # The effective input and the real half-branch counts in Theorem B

Public definition layer. This file imports only `MainDefinitions`,
`MainCoordinateDefinitions` and `MainSheetDefinitions`.

* `effectiveInput`, `HasEffectiveInput`: the pair (n, U^eff) of Lemma 1.1.
* `RealRayCount F t h`: in coordinates rotated so that the ray of angle `t` is
  the positive x-axis, and after a transverse shear (x,y) ↦ (x+τy,y), the
  complexified germ of `F` has a Weierstrass–Puiseux factorization in which
  exactly `h` sheets y = η(s), x = s^e, satisfy η(s) = O(s^{e+1}) (tangency to
  the ray, i.e. y = o(x)) and are real for small s > 0. Repeated sheets count
  repeatedly. This is r_R of Definition `def:bU`.
* `IsRayCount F r`: `r t` is such a count on every ray.
* `IsTangentSupport r T`: `T ⊆ (0,π]` contains every line on which a ray
  carries a nonzero count.
* `halfBranchTotal r T = ∑_{t ∈ T} (r t + r (t+π))`, so b = halfBranchTotal / 2.

No choice of a default value and no `finsum` occurs here: Theorem B is stated
relationally and asserts existence, uniqueness and finite support itself.
-/

noncomputable section
open Filter Set
open scoped Topology BigOperators

namespace MixedLoewner
open Analytic Characteristic PuiseuxSheets SlopeOperator

/-- Removing the homogeneous terms of degrees strictly less than `n` gives
the germ of the convergent Taylor tail ∑_{j ≥ n} Uⱼ. -/
def effectiveInput (U : ℂ → ℝ) (p : FormalMultilinearSeries ℝ ℂ ℝ)
    (n : ℕ) : ℂ → ℝ :=
  U - p.partialSum n

/-- `n` and `F` are the effective degree and effective input of Lemma 1.1. -/
def HasEffectiveInput (U : ℂ → ℝ) (bs : List ℂ) (n : ℕ) (F : ℂ → ℝ) : Prop :=
  ∃ p : FormalMultilinearSeries ℝ ℂ ℝ, HasFPowerSeriesAt U p 0 ∧
    EffectiveDegree p bs n ∧ F = effectiveInput U p n

/-- Some transverse preparation of the germ of `F`, rotated so that the ray of
angle `t` is the positive horizontal ray, has exactly `h` real sheets tangent
to that ray, counted with repetition. -/
def RealRayCount (F : ℂ → ℝ) (t : ℝ) (h : ℕ) : Prop :=
  ∃ (τ : ℝ) (G : ℂ × ℂ → ℂ) (P : PreparedGerm G),
    AnalyticAt ℂ G (0, 0) ∧
    (∀ᶠ z : ℝ × ℝ in 𝓝 (0, 0), (G (embedPair z)).im = 0) ∧
    realInput G =ᶠ[𝓝 0] rotInput (angle t) F ∘ tangentShear τ ∧
    (P.system.realPacket 0 (P.e + 1)).card = h

/-- `r` assigns to every oriented ray a real half-branch count of `F`. -/
def IsRayCount (F : ℂ → ℝ) (r : ℝ → ℕ) : Prop :=
  ∀ t : ℝ, RealRayCount F t (r t)

/-- The finite set `T ⊆ (0,π]` contains every tangent line carrying a count. -/
def IsTangentSupport (r : ℝ → ℕ) (T : Finset ℝ) : Prop :=
  (↑T : Set ℝ) ⊆ Ioc 0 Real.pi ∧
    ∀ t ∈ Ioc 0 Real.pi, t ∉ T → r t = 0 ∧ r (t + Real.pi) = 0

/-- Total number of real half-branches, with multiplicity, over the lines in `T`;
each line contributes its two rays t and t + π. -/
def halfBranchTotal (r : ℝ → ℕ) (T : Finset ℝ) : ℕ :=
  ∑ t ∈ T, (r t + r (t + Real.pi))

end MixedLoewner
