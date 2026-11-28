import MixedLoewner.AngularGauge

/-! The intrinsic polar recursion for homogeneous fields on the unit circle. -/
noncomputable section
open Complex
open scoped ComplexConjugate
namespace MixedLoewner.SlopeOperator

def radialVelocity (b : ℂ) (θ : ℝ) : ℂ := (conj (angle θ)+b*angle θ)/2

def angularVelocity (b : ℂ) (θ : ℝ) : ℂ := -ax b*ycoord (angle θ)+ay b*xcoord (angle θ)

def polarApply : List ℂ → ℕ → (ℝ → ℂ) → ℝ → ℂ
  | [], _, f => f
  | b::bs, m, f => fun θ =>
    (m+1:ℕ)*radialVelocity b θ*(polarApply bs (m+1) f θ) +
      angularVelocity b θ*deriv (polarApply bs (m+1) f) θ

end MixedLoewner.SlopeOperator
