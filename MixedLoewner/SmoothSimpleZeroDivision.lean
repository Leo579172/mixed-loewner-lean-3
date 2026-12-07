import MixedLoewner.SimpleZeroDivision
import MixedLoewner.SmoothParameterIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Smooth division through simple zeros

The Hadamard formula expresses a divided difference as the integral of the
first derivative along a segment. This is the smooth version of the
analytic division used by the relative Rolle induction.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff
namespace MixedLoewner.Analytic

lemma dslope_eq_integral_deriv (f : ℝ→ℝ) (hf : ContDiff ℝ ∞ f) (a x : ℝ) :
    dslope f a x = ∫ t : ℝ in (0:ℝ)..1, deriv f (a+t*(x-a)) := by
  have hd := (contDiff_infty_iff_deriv.mp hf).1
  have hc := (contDiff_infty_iff_deriv.mp hf).2.continuous
  by_cases hx : x=a
  · subst x
    simp [dslope_same]
  · rw [dslope_of_ne f hx,slope_def_field]
    have hint : IntervalIntegrable (fun t : ℝ => deriv f (a+t*(x-a))*(x-a)) volume 0 1 := by
      apply Continuous.intervalIntegrable
      exact (hc.comp (continuous_const.add (continuous_id.mul continuous_const))).mul continuous_const
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
      (f:=fun t : ℝ => f (a+t*(x-a))) (f':=fun t => deriv f (a+t*(x-a))*(x-a))
      (fun t _ => by
        simpa using (hd (a+t*(x-a))).hasDerivAt.comp t
          ((hasDerivAt_id t).mul_const (x-a) |>.const_add a)) hint
    simp only [zero_mul,add_zero,one_mul,add_sub_cancel] at he
    rw [intervalIntegral.integral_mul_const] at he
    exact (div_eq_iff (sub_ne_zero.mpr hx)).mpr he.symm

/-- The smooth Hadamard lemma in divided-difference form. -/
theorem dslope_smooth (f : ℝ→ℝ) (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    ContDiff ℝ ∞ (dslope f a) := by
  have hd : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hs : ContDiff ℝ ∞ (fun p : ℝ×ℝ => deriv f (a+p.2*(p.1-a))) :=
    hd.comp (contDiff_const.add (contDiff_snd.mul (contDiff_fst.sub contDiff_const)))
  convert contDiff_parameter_integral_unit _ hs using 1
  funext x
  exact dslope_eq_integral_deriv f hf a x

/-- Smooth input and divisor give a smooth removable quotient at each
simple zero of the divisor. -/
theorem simpleZeroQuotient_contDiffAt (f ρ : ℝ→ℝ) {t : ℝ}
    (hf : ContDiff ℝ ∞ f) (hρ : ContDiff ℝ ∞ ρ)
    (hvanish : ρ t=0 → f t=0) (hsimple : ρ t=0 → deriv ρ t≠0) :
    ContDiffAt ℝ ∞ (simpleZeroQuotient f ρ) t := by
  by_cases hz : ρ t=0
  · have hfz := hvanish hz
    have hfd := dslope_smooth f hf t
    have hρd := dslope_smooth ρ hρ t
    have hdn : dslope ρ t t≠0 := by simpa [dslope_same] using hsimple hz
    apply (hfd.contDiffAt.div hρd.contDiffAt hdn).congr_of_eventuallyEq
    filter_upwards [hρd.continuous.continuousAt.eventually_ne hdn] with y hy
    have hfe : f y=(y-t)*dslope f t y := by
      simpa only [smul_eq_mul,hfz,sub_zero] using (sub_smul_dslope f t y).symm
    have hρe : ρ y=(y-t)*dslope ρ t y := by
      simpa only [smul_eq_mul,hz,sub_zero] using (sub_smul_dslope ρ t y).symm
    by_cases hzy : ρ y=0
    · have hyt : y=t := by
        exact sub_eq_zero.mp ((mul_eq_zero.mp (hρe.symm.trans hzy)).resolve_right hy)
      subst y
      simp [simpleZeroQuotient,hz,dslope_same]
    · have hyt : y-t≠0 := by
        intro he
        exact hzy (sub_eq_zero.mp he ▸ hz)
      rw [simpleZeroQuotient,if_neg hzy,hfe,hρe,mul_div_mul_left _ _ hyt]
  · apply (hf.contDiffAt.div hρ.contDiffAt hz).congr_of_eventuallyEq
    filter_upwards [hρ.continuous.continuousAt.eventually_ne hz] with y hy
    simp [simpleZeroQuotient,hy]

/-- Global smooth division through a discrete collection of simple zeros. -/
theorem simpleZeroQuotient_smooth (f ρ : ℝ→ℝ)
    (hf : ContDiff ℝ ∞ f) (hρ : ContDiff ℝ ∞ ρ)
    (hvanish : ∀t, ρ t=0 → f t=0) (hsimple : ∀t, ρ t=0 → deriv ρ t≠0) :
    ContDiff ℝ ∞ (simpleZeroQuotient f ρ) :=
  contDiff_iff_contDiffAt.mpr (fun t =>
    simpleZeroQuotient_contDiffAt f ρ hf hρ (hvanish t) (hsimple t))

end MixedLoewner.Analytic
