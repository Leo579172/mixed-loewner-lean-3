import MixedLoewner.AngularComparison
import MixedLoewner.CartesianExtension

/-! # Holomorphic representatives of periodic real analytic functions

Local holomorphic continuations are glued on disks centered on the real
axis. Every intersection of two such disks contains the projections of
its points to the real axis, so the identity theorem ensures agreement. -/
noncomputable section
open Complex Filter Set Metric
open scoped Topology
namespace MixedLoewner.Crossings

private theorem extend_at {f : ℝ→ℂ} {t : ℝ} (hf : AnalyticAt ℝ f t) :
    ∃ H : ℂ→ℂ, AnalyticAt ℂ H (t:ℂ) ∧ ∀ᶠ x : ℝ in 𝓝 t, H (x:ℂ)=f x := by
  have ht : AnalyticAt ℝ (fun z : ℂ => f (t+z.re)) 0 :=
    hf.comp_of_eq (analyticAt_const.add (reCLM.analyticAt _)) (by simp)
  obtain ⟨V,hV,he⟩ := Analytic.exists_cartesian_holomorphic_extension ht
  let H := fun z : ℂ => V (z-(t:ℂ),0)
  have hsub : AnalyticAt ℂ (fun z : ℂ => (z-(t:ℂ),(0:ℂ))) (t:ℂ) :=
    (analyticAt_id.sub analyticAt_const).prod analyticAt_const
  refine ⟨H,hV.comp_of_eq hsub (by simp),?_⟩
  have hd : Tendsto (fun x : ℝ => ((x-t:ℝ):ℂ)) (𝓝 t) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => ((x-t:ℝ):ℂ)) := by fun_prop
    simpa only [sub_self,Complex.ofReal_zero] using (hc.continuousAt (x:=t)).tendsto
  filter_upwards [hd.eventually he] with x hx
  simpa [H] using hx

private structure ExtensionDisk (f : ℝ→ℂ) (t : ℝ) where
  radius : ℝ
  pos : 0<radius
  F : ℂ→ℂ
  regular : AnalyticOnNhd ℂ F (ball (t:ℂ) radius)
  trace : ∀ x : ℝ, (x:ℂ)∈ball (t:ℂ) radius → F (x:ℂ)=f x

private theorem disk_exists {f : ℝ→ℂ} {t : ℝ} (hf : AnalyticAt ℝ f t) :
    Nonempty (ExtensionDisk f t) := by
  obtain ⟨H,ha,he⟩ := extend_at hf
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp ha.eventually_analyticAt
  obtain ⟨s,hs,hs'⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨⟨min r s,lt_min hr hs,H,fun z hz => hr' ((mem_ball.mp hz).trans_le (min_le_left _ _)),?_⟩⟩
  intro x hx
  exact hs' (by simpa only [Complex.isometry_ofReal.dist_eq] using (mem_ball.mp hx).trans_le (min_le_right _ _))

/-- One-variable holomorphic germs agreeing on the real axis coincide. -/
theorem holomorphic_germ_ext {H J : ℂ→ℂ} {t : ℝ} (hH : AnalyticAt ℂ H (t:ℂ))
    (hJ : AnalyticAt ℂ J (t:ℂ)) (he : ∀ᶠ x : ℝ in 𝓝 t, H (x:ℂ)=J (x:ℂ)) :
    H =ᶠ[𝓝 (t:ℂ)] J := by
  apply (hH.frequently_eq_iff_eventually_eq hJ).mp
  have hd : Tendsto ((↑) : ℝ→ℂ) (𝓝[≠] t) (𝓝[≠] (t:ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with x hx
    change x≠t at hx
    exact fun he => hx (Complex.ofReal_injective he)
  exact hd.frequently ((he.filter_mono nhdsWithin_le_nhds).frequently)

private theorem disks_agree {f : ℝ→ℂ} {a b : ℝ} (A : ExtensionDisk f a) (B : ExtensionDisk f b)
    {z : ℂ} (ha : z∈ball (a:ℂ) A.radius) (hb : z∈ball (b:ℂ) B.radius) : A.F z=B.F z := by
  let U := ball (a:ℂ) A.radius ∩ ball (b:ℂ) B.radius
  have hs {t r : ℝ} (hz : z∈ball (t:ℂ) r) : (z.re:ℂ)∈ball (t:ℂ) r := by
    rw [mem_ball,Complex.isometry_ofReal.dist_eq,Real.dist_eq]
    have h := Complex.abs_re_le_norm (z-(t:ℂ))
    exact (by simpa using h : |z.re-t|≤‖z-(t:ℂ)‖).trans_lt hz
  have hup : (z.re:ℂ)∈U := ⟨hs ha,hs hb⟩
  have hU : IsOpen U := isOpen_ball.inter isOpen_ball
  have hx : ∀ᶠ x : ℝ in 𝓝 z.re, A.F (x:ℂ)= B.F (x:ℂ) := by
    filter_upwards [continuous_ofReal.continuousAt.tendsto.eventually (hU.mem_nhds hup)] with x hx
    exact (A.trace x hx.1).trans (B.trace x hx.2).symm
  have hg := holomorphic_germ_ext (A.regular _ hup.1) (B.regular _ hup.2) hx
  exact (A.regular.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (B.regular.mono inter_subset_right) (((convex_ball (a:ℂ) _).inter (convex_ball (b:ℂ) _)).isPreconnected)
    hup hg ⟨ha,hb⟩

/-- Every globally real analytic complex-valued real function has one
holomorphic representative near the whole real axis. -/
theorem holomorphic_of_real_analytic {f : ℝ→ℂ} (hf : ∀ t, AnalyticAt ℝ f t) :
    ∃ H : ℂ→ℂ, (∀ t : ℝ, AnalyticAt ℂ H (t:ℂ)) ∧ (∀ t : ℝ, H (t:ℂ)=f t) := by
  classical
  let disks (t : ℝ) := (disk_exists (hf t)).some
  let S (z : ℂ) (t : ℝ) := z∈ball (t:ℂ) (disks t).radius
  let H (z : ℂ) := if h : ∃ t, S z t then (disks h.choose).F z else 0
  have hE {z : ℂ} {t : ℝ} (h : S z t) : H z=(disks t).F z := by
    have hx : ∃ t, S z t := ⟨t,h⟩
    simp only [H,dif_pos hx]
    exact disks_agree _ _ hx.choose_spec h
  refine ⟨H,?_,?_⟩
  · intro t
    have hx : S (t:ℂ) t := mem_ball_self (disks t).pos
    apply ((disks t).regular _ hx).congr
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    exact (hE hz).symm
  · intro t
    have hx : S (t:ℂ) t := mem_ball_self (disks t).pos
    exact (hE hx).trans ((disks t).trace t hx)

theorem periodPair_of_analytic {F G : ℝ→ℝ} (hF : ∀ t, AnalyticAt ℝ F t)
    (hG : ∀ t, AnalyticAt ℝ G t) (pf : Function.Periodic F (2*Real.pi))
    (pg : Function.Periodic G (2*Real.pi)) : Nonempty (PeriodPair F G) := by
  let f (x : ℝ) : ℂ := (F x:ℂ)+I*(G x:ℂ)
  have hf (x : ℝ) : AnalyticAt ℝ f x :=
    ((ofRealCLM.analyticAt _).comp (hF x)).add (analyticAt_const.mul ((ofRealCLM.analyticAt _).comp (hG x)))
  obtain ⟨H,hH,hT⟩ := holomorphic_of_real_analytic hf
  let T := 2*Real.pi
  have he : (fun z : ℂ => H (z+(T:ℂ))) =ᶠ[𝓝 (0:ℂ)] H := by
    apply holomorphic_germ_ext (t:=0) (by
      apply (hH T).comp_of_eq (analyticAt_id.add analyticAt_const)
      simp) (by simpa using hH 0)
    filter_upwards with t
    change H ((t:ℂ)+(T:ℂ))=H (t:ℂ)
    rw [←Complex.ofReal_add,hT,hT]
    simp [f,T,pf t,pg t]
  refine ⟨⟨H,fun t _ => hH t,fun t => ?_,fun t => ?_,?_⟩⟩
  · simp [hT,f]
  · simp [hT,f]
  · have ht : Tendsto (fun s : ℝ => (⟨0,s⟩:ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ => (⟨0,s⟩:ℂ)) := by
        convert (continuous_ofReal.mul (continuous_const (y:=I))) using 1
        funext s; apply Complex.ext <;> simp
      simpa using (hc.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually he] with s hs
    convert hs using 2 <;> apply Complex.ext <;> simp [T]

end MixedLoewner.Crossings
