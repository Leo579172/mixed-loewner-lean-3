import MixedLoewner.ContourParameter
import Mathlib.Analysis.Calculus.Deriv.Prod
import MixedLoewner.NewtonReconstruction

/-! # Preparation of an analytic zero packet over one complex parameter

For a bivariate holomorphic family, no bound on the fiber degree is needed.
The pole-free contour yields holomorphic power sums. Newton identities
produce holomorphic coefficients of the monic polynomial whose multiset of
roots is precisely that of the fiber inside the chosen disk. The convergent
Puiseux theorem then parameterizes this packet after one ramification.
-/
noncomputable section
open Complex Metric Set Filter Polynomial MixedLoewner.NewtonReconstruction
open scoped Topology BigOperators Real
namespace MixedLoewner.Analytic

theorem disk_parameter_close {F : ℂ × ℂ → ℂ} {c : ℂ} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hF : ContinuousOn F (closedBall (0:ℂ) R ×ˢ closedBall c r))
    (hn : ∀ z ∈ sphere c r, F (0,z) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ R ∧ ∀ x ∈ closedBall (0:ℂ) δ, ∀ z ∈ sphere c r,
      ‖F (x,z) - F (0,z)‖ < ‖F (0,z)‖ := by
  have hminC : ContinuousOn (fun z => ‖F (0,z)‖) (sphere c r) :=
    (hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hz => ⟨mem_closedBall_self hR.le,sphere_subset_closedBall hz⟩)).norm
  obtain ⟨w,hw,hmin⟩ := (isCompact_sphere c r).exists_isMinOn
    ⟨circleMap c r 0,circleMap_mem_sphere c hr.le _⟩ hminC
  have hwpos := norm_pos_iff.mpr (hn w hw)
  obtain ⟨d,hd,hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (((isCompact_closedBall (0:ℂ) R).prod (isCompact_closedBall c r)).uniformContinuousOn_of_continuous hF) _ hwpos
  let δ := min R d / 2
  have hp : 0 < δ := half_pos (lt_min hR hd)
  have h1 : δ < min R d := half_lt_self (lt_min hR hd)
  have hδR := h1.trans_le (min_le_left _ _)
  refine ⟨δ,hp,hδR.le,?_⟩
  intro x hx z hz
  have hzK := sphere_subset_closedBall hz
  have hdist : dist (x,z) ((0:ℂ),z) < d := by
    rw [Prod.dist_eq,dist_self,max_eq_left (dist_nonneg)]
    exact (mem_closedBall.mp hx).trans_lt (h1.trans_le (min_le_right _ _))
  have he := hclose (x,z) ⟨closedBall_subset_closedBall hδR.le hx, hzK⟩
    (0,z) ⟨mem_closedBall_self hR.le,hzK⟩ hdist
  exact (show ‖F (x,z)-F (0,z)‖ < ‖F (0,w)‖ by simpa only [dist_eq_norm] using he).trans_le (hmin hz)

private def sndPartial (F : ℂ × ℂ → ℂ) (p : ℂ × ℂ) := fderiv ℂ F p (0,1)

private theorem sndPartial_eq {F : ℂ × ℂ → ℂ} {x z : ℂ} (h : AnalyticAt ℂ F (x,z)) :
    deriv (fun w => F (x,w)) z = sndPartial F (x,z) := by
  have hpair : HasDerivAt (fun w : ℂ => (x,w)) (0,1) z :=
    HasDerivAt.prodMk (hasDerivAt_const z x) (hasDerivAt_id z)
  exact (h.differentiableAt.hasFDerivAt.comp_hasDerivAt z hpair).deriv

def fiberRoots (F : ℂ × ℂ → ℂ) (c : ℂ) (r : ℝ) (t : ℂ) : Multiset ℂ :=
  analyticDiskRootMultiset (fun z => F (t,z)) c r

/-- Constancy of cardinality and holomorphicity of *every* power sum, even
where roots collide. -/
theorem fiber_card_and_moments (F : ℂ × ℂ → ℂ) (c : ℂ) {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R)
    (hF : AnalyticOnNhd ℂ F (closedBall (0:ℂ) R ×ˢ closedBall c r))
    (hn : ∀ z ∈ sphere c r, F (0,z) ≠ 0) :
    (∀ᶠ t in 𝓝 (0:ℂ), (fiberRoots F c r t).card = (fiberRoots F c r 0).card) ∧
      ∀ k : ℕ, AnalyticAt ℂ (fun t => moment (fiberRoots F c r t) k) 0 := by
  obtain ⟨δ,hδ,hδR,hclose⟩ := disk_parameter_close hr hR hF.continuousOn hn
  have hne (x : ℂ) (hx : x ∈ closedBall (0:ℂ) δ) (z : ℂ) (hz : z ∈ sphere c r) : F (x,z) ≠ 0 := by
    intro h; simpa [h] using hclose x hx z hz
  have hslice (x : ℂ) (hx : x ∈ closedBall (0:ℂ) δ) : AnalyticOnNhd ℂ (fun z => F (x,z)) (closedBall c r) :=
    fun z hz => (hF (x,z) ⟨closedBall_subset_closedBall hδR hx,hz⟩).comp (analyticAt_const.prod analyticAt_id)
  have h0 := hslice 0 (mem_closedBall_self hδ.le)
  constructor
  · filter_upwards [closedBall_mem_nhds (0:ℂ) hδ] with t ht
    simp only [fiberRoots,analyticDiskRootMultiset_card]
    exact analytic_rouche_disk c hr h0 (hslice t ht) (fun z hz =>
      hclose t ht z (by simpa [mem_sphere,dist_eq_norm] using hz))
  · intro k
    let H (p : ℂ × ℂ) := p.2^k * (sndPartial F p / F p)
    have hH : AnalyticOnNhd ℂ H (closedBall (0:ℂ) δ ×ˢ sphere c r) := by
      intro p hp
      have ha := hF p ⟨closedBall_subset_closedBall hδR hp.1,sphere_subset_closedBall hp.2⟩
      have hD : AnalyticAt ℂ (sndPartial F) p :=
        ((ContinuousLinearMap.apply ℂ ℂ ((0,1) : ℂ × ℂ)).analyticAt _).comp ha.fderiv
      exact (analyticAt_snd.pow k).mul (hD.div ha (hne _ hp.1 _ hp.2))
    have hinteg := analyticAt_circleIntegral_param H c 0 hr hδ hH
    apply (analyticAt_const.mul hinteg :
      AnalyticAt ℂ (fun t => (2*(Real.pi:ℂ)*I)⁻¹ * ∮ z in C(c,r), H (t,z)) 0).congr
    filter_upwards [closedBall_mem_nhds (0:ℂ) hδ] with t ht
    have he := contourMoment_eq_powerSum (fun z => F (t,z)) c hr (hslice t ht)
      (fun z hz => hne t ht z (by simpa [mem_sphere,dist_eq_norm] using hz)) k
    change _ = ((fiberRoots F c r t).map (fun a => a^k)).sum
    unfold fiberRoots
    rw [← he]
    simp only [contourMoment,Pi.mul_apply]
    congr 1
    apply circleIntegral.integral_congr hr.le
    intro z hz
    change _ = z^k * (deriv (fun w => F (t,w)) z / F (t,z))
    rw [sndPartial_eq (hF (t,z) ⟨closedBall_subset_closedBall hδR ht,sphere_subset_closedBall hz⟩)]

/-- A single finite ramification supplies a full convergent root list for
a bivariate analytic family in a disk with zero-free central boundary. -/
theorem convergent_analytic_fiber_roots (F : ℂ × ℂ → ℂ) (c : ℂ) {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R)
    (hF : AnalyticOnNhd ℂ F (closedBall (0:ℂ) R ×ˢ closedBall c r))
    (hn : ∀ z ∈ sphere c r, F (0,z) ≠ 0) :
    ∃ E : ℕ, 0 < E ∧ ∃ hs : List (ℂ → ℂ),
      hs.length = (fiberRoots F c r 0).card ∧ (∀ a ∈ hs, AnalyticAt ℂ a 0) ∧
      ∀ᶠ t in 𝓝 0, fiberRoots F c r (t^E) = (hs.map (fun a => a t) : List ℂ) := by
  obtain ⟨hc,hm⟩ := fiber_card_and_moments F c hr hR hF hn
  exact analytic_roots_of_moments hc (fun k _ _ => hm k)

/-- The prepared monic polynomial has analytic coefficients at the parameter origin. -/
theorem analytic_fiber_coefficients (F : ℂ × ℂ → ℂ) (c : ℂ) {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R)
    (hF : AnalyticOnNhd ℂ F (closedBall (0:ℂ) R ×ˢ closedBall c r))
    (hn : ∀ z ∈ sphere c r, F (0,z) ≠ 0) (j : ℕ) :
    AnalyticAt ℂ (fun t => (rootPolynomial (fiberRoots F c r t)).coeff j) 0 := by
  obtain ⟨hc,hm⟩ := fiber_card_and_moments F c hr hR hF hn
  exact analytic_coefficients hc (fun k _ _ => hm k) j

end MixedLoewner.Analytic
