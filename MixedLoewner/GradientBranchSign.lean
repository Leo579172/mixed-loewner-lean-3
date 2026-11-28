import MixedLoewner.GradientBranchPreparation
import MixedLoewner.GradientPolynomialSign
import MixedLoewner.GradientCircle

/-! Intrinsic critical sign for the original analytic potential, without Taylor
truncation. The angular critical germ is prepared after removal of its common
coordinate divisor, and every real sheet is tested by the analytic arc lemma. -/
noncomputable section
open Complex Filter Set
open scoped Topology
namespace MixedLoewner.Analytic.Gradient

private theorem sign_in_halfplane {u : ℂ → ℝ} (hu : AnalyticAt ℝ u 0) {s : ℝ} (hs : s*s=1)
    {F : ℂ × ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (hn : ¬ F=ᶠ[𝓝 0] 0)
    (res : ∀ᶠ z : ℂ in 𝓝 0, F ((s*z.re:ℝ),(z.im:ℂ))=(angularD u z:ℂ)) :
    ∀ᶠ z : ℂ in 𝓝 0, 0<s*z.re → angularD u z=0 → radialD u z≠0 →
      0<(u z-u 0)*radialD u z := by
  classical
  obtain ⟨k,G,hG,ext,nonvertical⟩ := remove_vertical_factor hF hn
  obtain ⟨E,hE,L,anal,_,R,_,hR,hroots⟩ := germ_puiseux_product_full hG nonvertical
  let T (z : ℂ) : ℝ := (s*z.re)^(E:ℝ)⁻¹
  have hne : (E:ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hE.ne')
  have cT : Tendsto T (𝓝 0) (𝓝 0) := by
    simpa [T,Real.zero_rpow hne] using (((Real.continuous_rpow_const (inv_nonneg.mpr (Nat.cast_nonneg E))).comp
      (continuous_const.mul Complex.continuous_re)).continuousAt (x:=(0:ℂ))).tendsto
  have co : Tendsto ((↑) : ℝ → ℂ) (𝓝 0) (𝓝 0) := by simpa using Complex.continuous_ofReal.continuousAt (x:=0).tendsto
  have cp : Tendsto (fun z : ℂ => (((s*z.re:ℝ):ℂ),(z.im:ℂ))) (𝓝 0) (𝓝 0) := by
    exact (co.comp (by simpa using (continuous_const.mul Complex.continuous_re).continuousAt (x:=(0:ℂ)).tendsto)).prodMk_nhds
      (co.comp (by simpa using Complex.continuous_im.continuousAt (x:=(0:ℂ)).tendsto))
  let γ (a : ℂ → ℂ) (t : ℝ) := ((s*t^E:ℝ):ℂ)+((a (t:ℂ)).re:ℂ)*I
  let good (z : ℂ) := angularD u z=0 → radialD u z≠0 → 0<(u z-u 0)*radialD u z
  have branch (a : ℂ → ℂ) (ha : a∈L) : ∀ᶠ z in 𝓝 (0:ℂ), 0<s*z.re → good (γ a (T z)) := by
    have ca := ((anal a ha).1.restrictScalars (𝕜:=ℝ)).comp_of_eq (ofRealCLM.analyticAt 0) (by simp)
    have cg : AnalyticAt ℝ (γ a) 0 := ((ofRealCLM.analyticAt _).comp
      (analyticAt_const.fun_mul (analyticAt_id.pow E))).fun_add
      (((ofRealCLM.analyticAt _).comp ((reCLM.analyticAt _).comp ca)).fun_mul analyticAt_const)
    have g0 : γ a 0=0 := by simp [γ,(anal a ha).2,zero_pow hE.ne']
    have sn : s≠0 := by intro h; simp [h] at hs
    have ng : ∀ᶠ t : ℝ in 𝓝[>] 0, γ a t≠0 := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
      intro eq
      have re := congrArg Complex.re eq
      simp only [γ,add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero,zero_re] at re
      exact (mul_ne_zero sn (pow_ne_zero _ ht.ne')) re
    have h := cT.eventually (eventually_nhdsWithin_iff.mp (arc_critical_sign hu cg g0 ng))
    exact h.mono fun z hh hx => hh (Real.rpow_pos_of_pos hx _)
  have sm : ∀ᶠ z : ℂ in 𝓝 0, ‖(z.im:ℂ)‖<R := by
    exact ((Complex.continuous_ofReal.comp Complex.continuous_im).norm.continuousAt (x:=(0:ℂ))).eventually_lt_const (by simpa)
  filter_upwards [res,cp.eventually ext,(co.comp cT).eventually hroots,sm,
    (Filter.eventually_all_finset L.toFinset).mpr (fun a ha => branch a (by simpa using ha))]
    with z he hext roots small paths
  intro hx hc
  have ep : (T z)^E=s*z.re := Real.rpow_inv_natCast_pow hx.le hE.ne'
  have nm : (((s*z.re:ℝ):ℂ))≠0 := by exact_mod_cast hx.ne'
  have ge : G (((s*z.re:ℝ):ℂ),(z.im:ℂ))=0 := by
    rw [hc,Complex.ofReal_zero] at he
    change F (((s*z.re:ℝ):ℂ),(z.im:ℂ)) = ((s*z.re:ℝ):ℂ)^k * G _ at hext
    exact (mul_eq_zero.mp (hext.symm.trans he)).resolve_left (pow_ne_zero _ nm)
  have mg := (roots.2.1 (z.im:ℂ)).mpr ⟨small,by simpa only [Function.comp_apply,← Complex.ofReal_pow,ep] using ge⟩
  obtain ⟨a,ha,av⟩ := List.mem_map.mp mg
  have ez : γ a (T z)=z := by
    apply Complex.ext
    · simp only [γ,add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero,ep,←mul_assoc,hs,one_mul]
    · simpa only [γ,add_im,ofReal_im,mul_im,ofReal_re,I_re,I_im,mul_one,zero_mul,add_zero,zero_add,Function.comp_apply]
        using congrArg Complex.re av
  exact (ez ▸ paths a (by simpa using ha) hx) hc

theorem analytic_criticalSign {u : ℂ → ℝ} (hu : AnalyticAt ℝ u 0)
    (iso : IsolatedZero (dz (asComplex u))) : criticalSign u := by
  have hA : AnalyticAt ℝ (angularD u) 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ).analyticAt_bilinear _).comp
      ((analyticAt_const.mul analyticAt_id).prod hu.fderiv)
  obtain ⟨F,hF,hres⟩ := exists_cartesian_holomorphic_extension ((ofRealCLM.analyticAt _).comp hA)
  obtain ⟨R,hR,hiso⟩ := iso.2
  have ev : ∀ᶠ z : ℂ in 𝓝[≠] 0, angularD u z=0 → radialD u z≠0 := by
    have b : ∀ᶠ z : ℂ in 𝓝 0, z ∈ Metric.ball 0 R := Metric.ball_mem_nhds _ hR
    filter_upwards [hu.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      b.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z au hz (z0 : z≠0)
    exact radial_ne_of_dz au z0 (hiso z (norm_pos_iff.mpr z0) (by simpa [Metric.mem_ball] using hz))
  by_cases flat : ∀ᶠ z : ℂ in 𝓝 0, angularD u z=0
  · filter_upwards [sign_when_tangential_flat hu flat,ev] with z h he
    exact fun c => h (he c)
  · have half (s : ℝ) (hs : s*s=1) : ∀ᶠ z : ℂ in 𝓝 0, 0<s*z.re →
        angularD u z=0 → radialD u z≠0 → 0<(u z-u 0)*radialD u z := by
      let G (w : ℂ × ℂ) := F ((s:ℂ)*w.1,w.2)
      have gA : AnalyticAt ℂ G 0 := hF.comp_of_eq ((analyticAt_const.mul analyticAt_fst).prod analyticAt_snd) (by simp)
      have rG : ∀ᶠ z : ℂ in 𝓝 0, G (((s*z.re:ℝ):ℂ),(z.im:ℂ))=(angularD u z:ℂ) := by
        filter_upwards [hres] with z e
        simpa [G,← Complex.ofReal_mul,← mul_assoc,hs] using e
      apply sign_in_halfplane hu hs gA _ rG
      intro zero; apply flat
      have tend : Tendsto (fun z : ℂ => (((s*z.re:ℝ):ℂ),(z.im:ℂ))) (𝓝 0) (𝓝 0) := by
        simpa using (((Complex.continuous_ofReal.comp (continuous_const.mul Complex.continuous_re)).prodMk
          (Complex.continuous_ofReal.comp Complex.continuous_im)).continuousAt (x:=(0:ℂ))).tendsto
      filter_upwards [rG,tend.eventually zero] with z e eq
      exact Complex.ofReal_eq_zero.mp (e.symm.trans eq)
    have pos := half 1 (by norm_num)
    have neg := half (-1) (by norm_num)
    have vp := vertical_sign hu (s:=1) (by norm_num)
    have vn := vertical_sign hu (s:= -1) (by norm_num)
    filter_upwards [ev,pos.filter_mono nhdsWithin_le_nhds,neg.filter_mono nhdsWithin_le_nhds,
      vp.filter_mono nhdsWithin_le_nhds,vn.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with z hz p n ap an (nz : z≠0)
    intro crit
    have rad := hz crit
    rcases lt_trichotomy 0 z.re with h|h|h
    · exact p (by simpa using h) crit rad
    · have ne : z.im≠0 := fun e => nz (Complex.ext h.symm e)
      rcases lt_or_gt_of_ne ne with hi|hi
      · exact an h.symm (by simpa using hi) crit rad
      · exact ap h.symm (by simpa using hi) crit rad
    · exact n (by simpa using h) crit rad

end MixedLoewner.Analytic.Gradient
