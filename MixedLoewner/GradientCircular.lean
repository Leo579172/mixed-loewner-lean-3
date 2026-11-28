import MixedLoewner.GradientArcSign

/-! The case where the angular derivative vanishes on a whole neighborhood. -/
noncomputable section
open Complex Filter Set
open scoped Topology
namespace MixedLoewner.Analytic.Gradient

theorem sign_when_tangential_flat {u : ℂ → ℝ} (hu : AnalyticAt ℝ u 0)
    (hc : ∀ᶠ z : ℂ in 𝓝 0, fderiv ℝ u z (I*z)=0) :
    ∀ᶠ z : ℂ in 𝓝[≠] 0, fderiv ℝ u z z≠0 → 0<(u z-u 0)*fderiv ℝ u z z := by
  obtain ⟨R,hR,hb⟩ := Metric.eventually_nhds_iff.mp (hc.and hu.eventually_analyticAt)
  have radial (z : ℂ) (hz : ‖z‖<R) : u z=u (‖z‖:ℝ) := by
    let C := circleMap 0 ‖z‖
    have cd (θ : ℝ) : HasDerivAt (fun x => u (C x)) 0 θ := by
      have hw : dist (C θ) 0 < R := by simpa [C,norm_circleMap_zero] using hz
      obtain ⟨crit,an⟩ := hb hw
      have hd : HasDerivAt (fun x => u (C x)) (fderiv ℝ u (C θ) (C θ * I)) θ :=
        an.differentiableAt.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_circleMap 0 ‖z‖ θ)
      rwa [mul_comm (C θ) I,crit] at hd
    have e := is_const_of_deriv_eq_zero (fun x => (cd x).differentiableAt) (fun x => (cd x).deriv) z.arg 0
    simpa [C,circleMap_zero,Complex.norm_mul_exp_arg_mul_I] using e
  have ray : ∀ᶠ r : ℝ in 𝓝[>] 0, fderiv ℝ u (r:ℂ) (I*(r:ℂ))=0 →
      fderiv ℝ u (r:ℂ) (r:ℂ)≠0 → 0<(u (r:ℂ)-u 0)*fderiv ℝ u (r:ℂ) (r:ℂ) :=
    arc_critical_sign hu (ofRealCLM.analyticAt _) (by simp)
      (by filter_upwards [self_mem_nhdsWithin] with r (hr : 0<r); exact_mod_cast hr.ne')
  have tn : Tendsto (fun z : ℂ => ‖z‖) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact (by simpa using continuous_norm.continuousAt (x:=(0:ℂ)).tendsto :
        Tendsto (fun z : ℂ => ‖z‖) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z (hz : z≠0); exact norm_pos_iff.mpr hz
  have ball : ∀ᶠ z : ℂ in 𝓝 (0:ℂ), z ∈ Metric.ball 0 R := Metric.ball_mem_nhds _ hR
  filter_upwards [tn.eventually ray,ball.filter_mono nhdsWithin_le_nhds] with z hgood hz
  have hsmall : ‖z‖<R := by simpa [Metric.mem_ball] using hz
  have rr := hb (y:=(‖z‖:ℂ)) (by simpa using hsmall)
  have az := (hb (y:=z) (by simpa using hsmall)).2
  let w : ℂ := (‖z‖:ℝ)
  have dil (v : ℂ) : HasDerivAt (fun x : ℝ => x • v) v 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).smul_const v
  have ds (v : ℂ) (an : AnalyticAt ℝ u v) :
      HasDerivAt (fun x : ℝ => u (x • v)) (fderiv ℝ u v v) 1 := by
    have ad : AnalyticAt ℝ u ((1:ℝ) • v) := by simpa
    simpa using ad.differentiableAt.hasFDerivAt.comp_hasDerivAt 1 (dil v)
  have hs : (fun x : ℝ => u (x • z)) =ᶠ[𝓝 1] fun x : ℝ => u (x • w) := by
    have st : ContinuousAt (fun x : ℝ => ‖x • z‖) 1 := (continuous_id.smul continuous_const).norm.continuousAt
    filter_upwards [st.eventually_lt_const (by simpa using hsmall),eventually_gt_nhds (by norm_num : (0:ℝ)<1)]
      with x hx hp
    rw [radial _ hx]
    congr 1
    simp [w,norm_smul,Real.norm_eq_abs,abs_of_pos hp,Complex.real_smul]
  have eq := (ds z az).congr_of_eventuallyEq hs.symm |>.unique (ds w rr.2)
  intro nz
  rw [radial z hsmall,eq]; exact hgood rr.1 (eq ▸ nz)

end MixedLoewner.Analytic.Gradient
