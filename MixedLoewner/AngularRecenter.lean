import MixedLoewner.MovingCenterTrace
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Evaluation of an analytic angular coefficient along a recentered arc -/
open Filter Set
open scoped Topology
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- Joint angular derivative with the first coordinate held fixed. -/
def angularDerivative (F : ℝ × ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => F
  | j+1 => fun p => fderiv ℝ (angularDerivative F j) p (0,1)

theorem angularDerivative_analytic {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : AnalyticAt ℝ F p) (j : ℕ) :
    AnalyticAt ℝ (angularDerivative F j) p := by
  induction j with
  | zero => exact h
  | succ j ih =>
    exact ((ContinuousLinearMap.apply ℝ ℝ ((0,1) : ℝ × ℝ)).analyticAt _).comp ih.fderiv

private theorem slice_deriv {G : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : DifferentiableAt ℝ G p) :
    deriv (fun v => G (p.1,v)) p.2 = fderiv ℝ G p (0,1) := by
  have hcurve : HasDerivAt (fun v : ℝ => (p.1,v)) (0,1) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  exact (h.hasFDerivAt.comp_hasDerivAt p.2 hcurve).deriv

theorem angularDerivative_slice {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : AnalyticAt ℝ F p) (j : ℕ) :
    angularDerivative F j p = iteratedDeriv j (fun w => F (p.1,w)) p.2 := by
  induction j generalizing p with
  | zero => simp [angularDerivative]
  | succ j ih =>
    have ct : ContinuousAt (fun v : ℝ => (p.1,v)) p.2 := continuousAt_const.prodMk continuousAt_id
    have near := ct.tendsto.eventually h.eventually_analyticAt
    have eq' : (fun w => angularDerivative F j (p.1,w)) =ᶠ[𝓝 p.2] iteratedDeriv j (fun w => F (p.1,w)) :=
      near.mono (fun w hw => ih hw)
    exact (slice_deriv (angularDerivative_analytic h j).differentiableAt).symm.trans
      (by simpa [iteratedDeriv_succ] using eq'.deriv_eq)

private theorem analytic_affine {f : ℝ → ℝ} (b c y : ℝ) (hf : AnalyticAt ℝ f (b+c*y)) (j : ℕ) :
    iteratedDeriv j (fun v => f (b+c*v)) y = c^j * iteratedDeriv j f (b+c*y) := by
  induction j generalizing y with
  | zero => simp
  | succ j ih =>
    have hA : HasDerivAt (fun z : ℝ => b+c*z) c y := by
      simpa using (hasDerivAt_const y b).add ((hasDerivAt_id y).const_mul c)
    have eq' : iteratedDeriv j (fun v => f (b+c*v)) =ᶠ[𝓝 y] (fun z => c^j * iteratedDeriv j f (b+c*z)) :=
      (hA.continuousAt.tendsto.eventually hf.eventually_analyticAt).mono (fun _ h => ih _ h)
    have hs : AnalyticAt ℝ (iteratedDeriv j f) (b+c*y) := by
      rw [iteratedDeriv_eq_iterate]
      exact hf.iterated_deriv _
    have der := ((hs.differentiableAt.hasDerivAt.comp y hA).const_mul (c^j)).deriv
    simp only [Function.comp_apply] at der
    rw [iteratedDeriv_succ, eq'.deriv_eq, der, iteratedDeriv_succ, pow_succ]
    ring

/-- The physical derivative at a translated center is a power times an analytic
unit-scale coefficient. Its central value is the corresponding angular
derivative of the leading angular profile. Zero central values are allowed.

The angular expansion is required as a germ in the angular variable for every
sufficiently small positive parameter. This condition allows differentiation
of the actual functions before evaluation along the moving arc. -/
theorem recentered_transverse_trace
    (A : ℝ → ℝ → ℝ) (b v : ℝ → ℝ) (G : ℝ × ℝ → ℝ) (k P j : ℕ) (a : ℝ)
    (hv : AnalyticAt ℝ v 0) (h0 : v 0 = a) (hG : AnalyticAt ℝ G (0,a))
    (hchart : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (fun w => A t (b t + t^P*w)) =ᶠ[𝓝 (v t)] (fun w => t^k * G (t,w)))
    (hA : ∀ᶠ t in 𝓝[>] (0:ℝ), AnalyticAt ℝ (A t) (b t + t^P*v t)) :
    ∃ C : ℝ → ℝ, AnalyticAt ℝ C 0 ∧
      C 0 = iteratedDeriv j (fun w => G (0,w)) a ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), iteratedDeriv j (A t) (b t+t^P*v t) = t^k/t^(P*j) * C t := by
  let C := fun t => angularDerivative G j (t,v t)
  have hpath : AnalyticAt ℝ (fun t => (t,v t)) 0 := analyticAt_id.prod hv
  have hz : ((0 : ℝ),v 0) = (0,a) := by rw [h0]
  have hC : AnalyticAt ℝ C 0 := (angularDerivative_analytic hG j).comp_of_eq hpath hz
  refine ⟨C,hC,?_,?_⟩
  · simpa [C,h0] using angularDerivative_slice hG j
  have hnear := hpath.continuousAt.tendsto.eventually (hz.symm ▸ hG.eventually_analyticAt)
  filter_upwards [hchart, hA, nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with t hchartt hAt hGt hpos
  have hslice : AnalyticAt ℝ (fun w => G (t,w)) (v t) :=
    hGt.comp (analyticAt_const.prod analyticAt_id)
  have eq' := hchartt.iteratedDeriv_eq j
  rw [analytic_affine _ _ _ hAt j, iteratedDeriv_const_mul hslice.contDiffAt (t^k)] at eq'
  rw [show C t = iteratedDeriv j (fun w => G (t,w)) (v t) from angularDerivative_slice hGt j]
  rw [← pow_mul] at eq'
  have hne : t^(P*j) ≠ 0 := pow_ne_zero _ (ne_of_gt hpos)
  apply (mul_left_cancel₀ hne)
  calc
    _ = t^k * _ := eq'
    _ = _ := by field_simp

end
end MixedLoewner.RamifiedTrace
