import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic

/-! Smooth dependence on a real parameter of integration over a fixed compact interval. -/
namespace MixedLoewner.Analytic
open Filter MeasureTheory Set Metric
open scoped Topology ContDiff Interval

/-- Derivative in the first variable of a two-variable real function. -/
noncomputable def parameterDerivative (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ F p (1, 0)

theorem contDiff_parameterDerivative {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (parameterDerivative F) := by
  exact (hF.fderiv_right (by simp)).clm_apply contDiff_const

theorem hasDerivAt_parameter_integral_unit (F : ℝ × ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (x₀ : ℝ) :
    HasDerivAt (fun x => ∫ t : ℝ in (0 : ℝ)..1, F (x, t))
      (∫ t : ℝ in (0 : ℝ)..1, parameterDerivative F (x₀, t)) x₀ := by
  have hD := contDiff_parameterDerivative hF
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hD.continuous.continuousOn : ContinuousOn (parameterDerivative F)
      (Icc (x₀ - 1) (x₀ + 1) ×ˢ Icc (0 : ℝ) 1))
  have hslice (x : ℝ) : Continuous (fun t => F (x, t)) :=
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  have hdslice (x : ℝ) : Continuous (fun t => parameterDerivative F (x, t)) :=
    hD.continuous.comp (continuous_const.prodMk continuous_id)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x t => F (x, t)) (F' := fun x t => parameterDerivative F (x, t))
    (bound := fun _ => C) (ε := 1) (by norm_num)
    (Filter.Eventually.of_forall fun x => (hslice x).aestronglyMeasurable)
    ((hslice x₀).intervalIntegrable 0 1)
    ((hdslice x₀).aestronglyMeasurable) ?_
    (intervalIntegrable_const) ?_).2
  · filter_upwards [] with t ht x hx
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      simpa [uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using Ioc_subset_Icc_self ht
    have hx' : x ∈ Icc (x₀ - 1) (x₀ + 1) := by
      rw [mem_ball, Real.dist_eq, abs_lt] at hx
      constructor <;> linarith [hx.1, hx.2]
    exact hC (x, t) ⟨hx', ht'⟩
  · filter_upwards [] with t ht x hx
    exact (hF.differentiable (by simp) (x, t)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))

/-- A globally smooth two-variable function has a smooth integral over the unit interval. -/
theorem contDiff_parameter_integral_unit (F : ℝ × ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x => ∫ t : ℝ in (0 : ℝ)..1, F (x, t)) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
      apply contDiff_zero.mpr
      exact (show Differentiable ℝ (fun x => ∫ t : ℝ in (0 : ℝ)..1, F (x, t)) from
        fun x => (hasDerivAt_parameter_integral_unit F hF x).differentiableAt).continuous
  | succ n ih =>
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by simp,
        contDiff_succ_iff_deriv]
      refine ⟨fun x => (hasDerivAt_parameter_integral_unit F hF x).differentiableAt, ?_, ?_⟩
      · intro impossible
        simp at impossible
      · have hder : deriv (fun x => ∫ t : ℝ in (0 : ℝ)..1, F (x, t)) =
            fun x => ∫ t : ℝ in (0 : ℝ)..1, parameterDerivative F (x, t) :=
          funext fun x => (hasDerivAt_parameter_integral_unit F hF x).deriv
        rw [hder]
        exact ih _ (contDiff_parameterDerivative hF)

end MixedLoewner.Analytic
