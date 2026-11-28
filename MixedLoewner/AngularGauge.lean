import MixedLoewner.MainPolynomialDefinitions
import MixedLoewner.SlopeSymbolGeometry
import MixedLoewner.LeadingTerm

/-! # Angular reparameterization and rotated slope charts

A positive slope recurrence transforms to a positive angular recurrence.
The normalized homogeneous output is independent of the oriented rotation
used to set up the local slope coordinate. -/

noncomputable section
open Complex Polynomial Filter
open scoped Topology BigOperators ComplexConjugate
namespace MixedLoewner.SlopeOperator

open Analytic
def speed (θ : ℝ) : ℝ := 1/(Real.cos θ)^2

def gauge (M q : ℕ) (F : ℝ → ℝ) (θ : ℝ) : ℝ :=
  speed θ^q * Real.cos θ^M * F (Real.tan θ)

def gaugeAlpha (M q : ℕ) (a : ℝ → ℝ) (θ : ℝ) :=
  ((M:ℝ)-2*q)*Real.tan θ+speed θ*a (Real.tan θ)

def gaugeRemainder (r : ℝ → ℝ) (θ : ℝ) := speed θ^2*r (Real.tan θ)

private theorem speed_hasDeriv {θ : ℝ} (h : Real.cos θ ≠ 0) :
    HasDerivAt speed (2*Real.tan θ*speed θ) θ := by
  have hh := (hasDerivAt_const θ (1:ℝ)).div ((Real.hasDerivAt_cos θ).pow 2) (pow_ne_zero 2 h)
  convert hh using 1
  simp [speed,Real.tan_eq_sin_div_cos]
  field_simp
  ring

private theorem cos_pow_hasDeriv (M : ℕ) (θ : ℝ) (h : Real.cos θ≠0) :
    HasDerivAt (fun a => Real.cos a^M) (-(M:ℝ)*Real.tan θ*Real.cos θ^M) θ := by
  cases M with
  | zero => simpa using hasDerivAt_const θ (1:ℝ)
  | succ M =>
    convert (Real.hasDerivAt_cos θ).pow (M+1) using 1
    simp [Real.tan_eq_sin_div_cos,pow_succ]
    field_simp
    ring

theorem speed_pos {θ : ℝ} (h : Real.cos θ≠0) : 0<speed θ :=
  one_div_pos.mpr (sq_pos_of_ne_zero h)

theorem gauge_analytic {F : ℝ → ℝ} {θ : ℝ} (h : Real.cos θ≠0) (hF : AnalyticAt ℝ F (Real.tan θ))
    (M q : ℕ) : AnalyticAt ℝ (gauge M q F) θ := by
  have hs : AnalyticAt ℝ speed θ := analyticAt_const.div (Real.contDiff_cos.contDiffAt.analyticAt.pow 2) (pow_ne_zero 2 h)
  have ht : AnalyticAt ℝ Real.tan θ := by
    rw [show Real.tan=Real.sin/Real.cos from funext Real.tan_eq_sin_div_cos]
    exact Real.contDiff_sin.contDiffAt.analyticAt.div Real.contDiff_cos.contDiffAt.analyticAt h
  exact ((hs.pow q).mul (Real.contDiff_cos.contDiffAt.analyticAt.pow M)).mul (hF.comp ht)

theorem gauge_division {F G H a r : ℝ → ℝ} {θ : ℝ} (hcos : Real.cos θ≠0)
    (hG : AnalyticAt ℝ G (Real.tan θ))
    (he : F =ᶠ[𝓝 (Real.tan θ)] deriv G + a*G - r*H) (M j : ℕ) :
    gauge M (j+2) F =ᶠ[𝓝 θ] deriv (gauge M (j+1) G) +
      gaugeAlpha M (j+1) a * gauge M (j+1) G - gaugeRemainder r * gauge M j H := by
  have ht := (Real.hasDerivAt_tan hcos).continuousAt.tendsto
  filter_upwards [Real.continuous_cos.continuousAt.tendsto.eventually_ne hcos,
    ht.eventually hG.eventually_analyticAt,ht.eventually he] with t hc hg eqn
  have hd := ((((speed_hasDeriv hc).pow (j+1)).mul (cos_pow_hasDeriv M t hc)).mul
    (hg.differentiableAt.hasDerivAt.comp t (Real.hasDerivAt_tan hc))).deriv
  change _ = deriv (fun z => speed z^(j+1)*Real.cos z^M * G (Real.tan z)) t + _ - _
  simp only [Function.comp_apply] at hd
  rw [hd]
  change F (Real.tan t)=_ at eqn
  simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply] at eqn
  simp only [gauge,gaugeAlpha,gaugeRemainder,Pi.mul_apply,eqn,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  change speed t^(j+2)*(Real.cos t^M)*(deriv G _ + _ - _) =
    (_+_)*G _ + _*(deriv G _*speed t)+_ - _
  ring

theorem gauge_remainder_positive {r : ℝ → ℝ} {θ : ℝ} (hc : Real.cos θ≠0) (hr : 0<r (Real.tan θ)) :
    0<gaugeRemainder r θ := mul_pos (sq_pos_of_pos (speed_pos hc)) hr

/-- The slope expression for the intrinsic angular output normalized by its
principal symbol. The factor speed^d cos^M is precisely the angular gauge. -/
theorem normalized_output_in_angle (bs : List ℂ) (hb : ∀ b∈bs, ‖b‖<1)
    (m : ℕ) (F : ℂ[X]) (θ : ℝ) (hc : Real.cos θ≠0) :
    mixed bs (homogeneous (m+bs.length) F) (angle θ)/angularPrincipal bs (angle θ) =
      (((speed θ^bs.length * Real.cos θ^(m+bs.length) : ℝ):ℂ)) *
      ((LA bs.length (m+1) (slopeSymbol bs) F).eval (Real.tan θ:ℂ) /
        (slopeSymbol bs).eval (Real.tan θ:ℂ)) := by
  have hx : xcoord (angle θ)=(Real.cos θ:ℂ) := rfl
  have hy : ycoord (angle θ)=(Real.sin θ:ℂ) := rfl
  have hn : xcoord (angle θ)≠0 := Complex.ofReal_ne_zero.mpr hc
  have hs : ycoord (angle θ)/xcoord (angle θ)=(Real.tan θ:ℝ) := by rw [hy,hx,Real.tan_eq_sin_div_cos]; push_cast; rfl
  rw [mixed_homogeneous_LA bs m F _ hn,angularPrincipal_slope bs hn,homogeneous,hs,hx]
  have hA := slopeSymbol_ne_upper bs hb (Real.tan θ:ℝ) (by simp)
  have hC : (Real.cos θ:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hc
  simp only [speed,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_one,div_pow,pow_add,one_pow]
  rw [pow_right_comm (Real.cos θ:ℂ) 2 bs.length]
  have hh (v L A c : ℂ) (hc : c≠0) (hA : A≠0) :
      v*L/(c*A)=(1/c^2)*(v*c)*(L/A) := by field_simp; ring
  exact hh _ _ _ _ (pow_ne_zero _ hC) hA

end MixedLoewner.SlopeOperator
