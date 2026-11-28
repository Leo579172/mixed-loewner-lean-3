import MixedLoewner.GradientBranchIndex
import MixedLoewner.GradientBranchOrdering

/-! A single seam for all small circles, finite ordered angular fibers, and
analytic continuation across every positive radius by the simple-root theorem. -/
noncomputable section
open Complex Real Filter Set Metric
open scoped Topology
namespace MixedLoewner.Analytic.Gradient

theorem exists_nonzero_seam {u : ℂ → ℝ} (hu : AnalyticAt ℝ u 0)
    (iso : IsolatedZero (dz (asComplex u))) :
    ∃ c : ℂ, ‖c‖=1 ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, u (c*(r:ℂ))≠u 0 := by
  let f (z : ℂ) := u z-u 0
  have af : AnalyticAt ℝ f 0 := hu.fun_sub analyticAt_const
  have hn : ¬ f=ᶠ[𝓝 0] 0 := by
    intro e
    have eq : u =ᶠ[𝓝 0] fun _ => u 0 := e.mono (fun _ h => sub_eq_zero.mp h)
    have ac : asComplex u =ᶠ[𝓝 0] fun _ => (u 0:ℂ) := eq.mono (fun _ h => congrArg Complex.ofReal h)
    obtain ⟨R,hR,nz⟩ := iso.2
    have ball : ∀ᶠ z : ℂ in 𝓝 0, z ∈ Metric.ball 0 R := Metric.ball_mem_nhds _ hR
    have bot : ∀ᶠ z : ℂ in 𝓝[≠] 0, False := by
      filter_upwards [(ac.fderiv (𝕜:=ℝ)).filter_mono nhdsWithin_le_nhds,ball.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with z dzero hz (h : z≠0)
      exact nz _ (norm_pos_iff.mpr h) (by simpa [Metric.mem_ball] using hz) (by simp [dz,dzero])
    exact bot.exists.choose_spec
  obtain ⟨w,nfw⟩ := nonflat_line af hn
  have w0 : w≠0 := by intro e; apply nfw; simp [e,f]; rfl
  have aw : AnalyticAt ℝ (fun t : ℝ => f (t • w)) 0 :=
    af.comp_of_eq (analyticAt_id.smul analyticAt_const) (zero_smul _ _)
  have en := aw.eventually_eq_zero_or_eventually_ne_zero.resolve_left nfw
  let c : ℂ := w/(‖w‖:ℝ)
  have nw : ‖w‖≠0 := norm_ne_zero_iff.mpr w0
  refine ⟨c,by simp [c,norm_div,nw],?_⟩
  have htr : Tendsto (fun r : ℝ => r/‖w‖) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have H : Tendsto (fun r : ℝ => r/‖w‖) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_id.div_const ‖w‖).continuousAt (x:=(0:ℝ)).tendsto
      exact H.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0<r); exact div_ne_zero hr.ne' nw
  filter_upwards [htr.eventually en] with r hr
  have eq : (r/‖w‖) • w=c*(r:ℂ) := by simp [c,Complex.real_smul]; ring
  change u ((r/‖w‖) • w)-u 0≠0 at hr
  exact eq ▸ sub_ne_zero.mp hr

private theorem rotated_mem {c : ℂ} (hc : ‖c‖=1) {r : ℝ} (hr : 0<r) (s : ℝ) :
    c*circleMap 0 r s ∈ sphere 0 r := by
  simp [mem_sphere,dist_zero_right,norm_mul,hc,norm_circleMap_zero,abs_of_pos hr]

/-- Lift the finite geometric link to its angular coordinates in one open
period cut at a point outside the level. -/
theorem angular_section_fiber {u : ℂ → ℝ} {c : ℂ} (hc : ‖c‖=1) {r : ℝ} (hr : 0<r)
    (X : Finset ℂ) (mem : ∀ z, z∈X ↔ z∈sphere 0 r ∧ u z=u 0) (seam : u (c*(r:ℂ))≠u 0) :
    ∃ S : Finset ℝ, (∀ x, x∈S ↔ x∈Ioo 0 (2*π) ∧ u (c*circleMap 0 r x)=u 0) ∧ S.card=X.card := by
  classical
  let W (t : ℝ) := c*circleMap 0 r t
  let J : Set ℝ := {x | x∈Ioo 0 (2*π) ∧ u (W x)=u 0}
  have c0 : c≠0 := by intro e; simp [e] at hc
  have inj : Set.InjOn W J := by
    intro x hx y hy eq
    exact injOn_circleMap_of_abs_sub_le' (c:=(0:ℂ)) hr.ne' (a:=0) (b:=2*π) (by simp)
      ⟨hx.1.1.le,hx.1.2⟩ ⟨hy.1.1.le,hy.1.2⟩ (mul_left_cancel₀ c0 eq)
  have image : W '' J = (X:Set ℂ) := by
    ext z; constructor
    · rintro ⟨t,⟨_,hu⟩,rfl⟩; exact (mem _).mpr ⟨rotated_mem hc hr _,hu⟩
    · intro hz; obtain ⟨hs,uz⟩ := (mem _).mp hz
      have rev : c⁻¹*z∈sphere 0 |r| := by simpa [mem_sphere,dist_zero_right,norm_mul,hc,abs_of_pos hr] using hs
      rw [← image_circleMap_Ioc] at rev
      obtain ⟨t,ht,et⟩ := rev
      have ez : W t=z := by change c*(circleMap 0 r t)=z; rw [et,mul_inv_cancel_left₀ c0]
      have ht2 : t≠2*π := by
        rintro rfl
        have e : W (2*π)=c*(r:ℂ) := by change c*circleMap 0 r (2*π)=_; rw [(periodic_circleMap 0 r).eq]; simp [circleMap_zero]
        exact seam (e ▸ ez ▸ uz)
      exact ⟨t,⟨⟨ht.1,lt_of_le_of_ne ht.2 ht2⟩,ez ▸ uz⟩,ez⟩
  have ff : J.Finite := Set.Finite.of_finite_image (image ▸ X.finite_toSet) inj
  refine ⟨ff.toFinset,fun x => by simp [J,W],?_⟩
  have eq : ff.toFinset.image W=X := Finset.coe_inj.mp (by simpa using image)
  rw [← eq,Finset.card_image_of_injOn (by simpa using inj)]

/-- A simple angular zero persists as an analytic function of radius near any
given nonzero radius. -/
theorem lift_angular_zero {u : ℂ → ℝ} {c : ℂ} {r t : ℝ}
    (hu : AnalyticAt ℝ u (c*circleMap 0 r t)) (hv : u (c*circleMap 0 r t)=u 0)
    (ht : angularD u (c*circleMap 0 r t)≠0) :
    ∃ g : ℝ → ℝ, g r=t ∧ AnalyticAt ℝ g r ∧
      ∀ᶠ x in 𝓝 r, u (c*circleMap 0 x (g x))=u 0 := by
  let W (p : ℝ × ℝ) := c*circleMap 0 (r+p.1) p.2
  let F (p : ℝ × ℝ) := u (W p)-u 0
  have wa : AnalyticAt ℝ W (0,t) := by
    have ca : AnalyticAt ℝ (fun p : ℝ × ℝ => exp ((p.2:ℂ)*I)) (0,t) :=
      (analyticAt_cexp.restrictScalars (𝕜:=ℝ)).comp (((ofRealCLM.analyticAt _).comp analyticAt_snd).mul analyticAt_const)
    simpa only [W,circleMap_zero] using
      (analyticAt_const (v:=c)).fun_mul (((ofRealCLM.analyticAt _).comp (analyticAt_const.fun_add analyticAt_fst)).fun_mul ca)
  have eq : W (0,t)=c*circleMap 0 r t := by simp [W]
  have hF : AnalyticAt ℝ F (0,t) := (hu.comp_of_eq wa eq).fun_sub analyticAt_const
  have dv : fderiv ℝ F (0,t) (0,1)=angularD u (c*circleMap 0 r t) := by
    have line : HasDerivAt (fun s : ℝ => ((0:ℝ),s)) (0,1) t := (hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id t)
    have d₁ := hF.differentiableAt.hasFDerivAt.comp_hasDerivAt t line
    have circ : HasDerivAt (fun s : ℝ => c*circleMap 0 r s) (I*(c*circleMap 0 r t)) t := by
      convert (hasDerivAt_circleMap (0:ℂ) r t).const_mul c using 1; ring
    have d₂ := (hu.differentiableAt.hasFDerivAt.comp_hasDerivAt t circ).sub_const (u 0)
    apply d₁.unique; simpa [Function.comp_def,F,W,angularD] using d₂
  obtain ⟨b,b0,ba,eb,_⟩ := NewtonBranch.analytic_implicit_branch hF (by simp [F,eq,hv]) (dv ▸ ht)
  have sub : AnalyticAt ℝ (fun x : ℝ => x-r) r := analyticAt_id.fun_sub analyticAt_const
  refine ⟨fun x => b (x-r),by simpa using b0,ba.comp_of_eq sub (sub_self r),?_⟩
  have td : Tendsto (fun x : ℝ => x-r) (𝓝 r) (𝓝 0) := by simpa using sub.continuousAt.tendsto
  filter_upwards [td.eventually eb] with x hx
  simpa [F,W,add_comm r] using sub_eq_zero.mp hx

end MixedLoewner.Analytic.Gradient
