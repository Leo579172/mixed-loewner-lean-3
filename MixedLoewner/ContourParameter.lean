import MixedLoewner.ContourMoments
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # Holomorphic dependence of a fixed circle integral on a parameter

A compact parameter disk times the contour provides one uniform derivative
bound. Differentiation under the integral then proves holomorphic dependence
on the interior parameter disk. -/

noncomputable section
open Complex Set Filter Metric MeasureTheory
open scoped Topology BigOperators Real
namespace MixedLoewner.Analytic

private def fstPartial (H : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  fderiv ℂ H p (1,0)

private theorem fstPartial_deriv {H : ℂ × ℂ → ℂ} {x z : ℂ} (h : AnalyticAt ℂ H (x,z)) :
    HasDerivAt (fun t => H (t,z)) (fstPartial H (x,z)) x := by
  have hpair : HasDerivAt (fun t : ℂ => (t,z)) (1,0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const _ _)
  exact h.differentiableAt.hasFDerivAt.comp_hasDerivAt x hpair

theorem analyticAt_circleIntegral_param (H : ℂ × ℂ → ℂ) (c x₀ : ℂ)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hH : AnalyticOnNhd ℂ H (closedBall x₀ R ×ˢ sphere c r)) :
    AnalyticAt ℂ (fun x : ℂ => ∮ z in C(c,r), H (x,z)) x₀ := by
  let K := closedBall x₀ R ×ˢ sphere c r
  have hd_on : AnalyticOnNhd ℂ (fstPartial H) K := fun p hp =>
    ((ContinuousLinearMap.apply ℂ ℂ ((1,0) : ℂ × ℂ)).analyticAt _).comp (hH p hp).fderiv
  let Y := circleMap c r
  let V := deriv (circleMap c r)
  have hY : Continuous Y := continuous_circleMap _ _
  have hV : Continuous V := by
    change Continuous (fun t : ℝ => deriv (circleMap c r) t)
    simp only [deriv_circleMap]
    fun_prop
  have hVnorm (t : ℝ) : ‖V t‖ = r := by simp [V,deriv_circleMap,abs_of_pos hr]
  have hYm (t : ℝ) : Y t ∈ sphere c r := circleMap_mem_sphere _ hr.le _
  have hcomp {G : ℂ × ℂ → ℂ} (hg : ContinuousOn G K) {x : ℂ} (hx : x ∈ closedBall x₀ R) :
      Continuous (fun t : ℝ => V t * G (x,Y t)) :=
    hV.mul (hg.comp_continuous (continuous_const.prodMk hY) (fun t => ⟨hx,hYm t⟩))
  have hne : K.Nonempty := ⟨(x₀,Y 0),mem_closedBall_self hR.le,hYm 0⟩
  obtain ⟨p,hp,hmax⟩ := ((isCompact_closedBall x₀ R).prod (isCompact_sphere c r)).exists_isMaxOn
    hne hd_on.continuousOn.norm
  apply DifferentiableOn.analyticAt (s := ball x₀ R) _ (ball_mem_nhds _ hR)
  intro x hx
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hx)
  have hin (y : ℂ) (hy : y ∈ ball x δ) := ball_subset_closedBall (hsub hy)
  let F (y : ℂ) (t : ℝ) := V t * H (y,Y t)
  let D (y : ℂ) (t : ℝ) := V t * fstPartial H (y,Y t)
  have hFmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y)
      (volume.restrict (Set.uIoc 0 (2*Real.pi))) := by
    filter_upwards [ball_mem_nhds x hδ] with y hy
    exact (hcomp hH.continuousOn (hin y hy)).aestronglyMeasurable
  have hFint : IntervalIntegrable (F x) volume 0 (2*Real.pi) :=
    (hcomp hH.continuousOn (ball_subset_closedBall hx)).intervalIntegrable _ _
  have hDmeas : AEStronglyMeasurable (D x) (volume.restrict (Set.uIoc 0 (2*Real.pi))) :=
    (hcomp hd_on.continuousOn (ball_subset_closedBall hx)).aestronglyMeasurable
  have bound (t : ℝ) (y : ℂ) (hy : y ∈ ball x δ) :
      ‖D y t‖ ≤ r*‖fstPartial H p‖ := by
    unfold D
    rw [norm_mul,hVnorm]
    exact mul_le_mul_of_nonneg_left (hmax (show (y,Y t) ∈ K from ⟨hin y hy,hYm t⟩)) hr.le
  have diff (t : ℝ) (y : ℂ) (hy : y ∈ ball x δ) : HasDerivAt (fun y => F y t) (D y t) y :=
    (fstPartial_deriv (hH (y,Y t) ⟨hin y hy,hYm t⟩)).const_mul _
  have hi := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (bound := fun _ : ℝ => r*‖fstPartial H p‖)
    hδ hFmeas hFint hDmeas (Filter.Eventually.of_forall (fun t _ => bound t))
    intervalIntegrable_const (Filter.Eventually.of_forall (fun t _ => diff t))
  exact hi.2.differentiableAt.differentiableWithinAt

end MixedLoewner.Analytic
