import MixedLoewner.ChartDivision
import MixedLoewner.GermPreparation

/-! Finite extraction of a coordinate divisor before analytic plane-curve
preparation. A single line on which the germ is nonflat bounds the number
of vertical factors which can be divided out. -/
noncomputable section
open Complex Filter Set Metric
open scoped Topology
namespace MixedLoewner.Analytic.Gradient

theorem nonflat_line {K V : Type*} [RCLike K] [NormedAddCommGroup V] [NormedSpace K V]
    {F : V → K} (hF : AnalyticAt K F 0) (hn : ¬F=ᶠ[𝓝 0] 0) :
    ∃ w : V, ¬ (fun t : K => F (t • w)) =ᶠ[𝓝 0] 0 := by
  obtain ⟨R,hR,hA⟩ := hF.exists_ball_analyticOnNhd
  have hh : ∃ w ∈ ball (0 : V) R, F w≠0 := by
    by_contra! H
    exact hn (Filter.mem_of_superset (Metric.ball_mem_nhds _ hR) (fun x hx => H x hx))
  obtain ⟨w,hw,hv⟩ := hh
  have wn : ‖w‖<R := by simpa [mem_ball] using hw
  refine ⟨w,fun flat => hv ?_⟩
  let f (t : K) := F (t • w)
  have reg : AnalyticOnNhd K f (closedBall (0:K) 1) := by
    intro t ht
    have ab : ‖t‖≤1 := by simpa [mem_closedBall] using ht
    have aw : AnalyticAt K (fun t : K => t • w) t := analyticAt_id.smul analyticAt_const
    have aa : AnalyticAt K F (t • w) := hA (t • w) (mem_ball.mpr (by
      rw [dist_zero_right,norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg w) ab).trans_lt wn))
    exact AnalyticAt.comp (f:=fun t : K => t • w) aa aw
  have id := reg.eqOn_of_preconnected_of_eventuallyEq (f:=f) (g:=0) (fun _ _ => analyticAt_const)
    (convex_closedBall (0:K) 1).isPreconnected (by simp) flat
  simpa [f] using id (x:=(1:K)) (by simp [mem_closedBall])

/-- Every nonzero plane germ admits a finite coordinate power times a germ
which is regular in the transverse coordinate. -/
theorem remove_vertical_factor {F : ℂ × ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (hn : ¬F=ᶠ[𝓝 0] 0) :
    ∃ k : ℕ, ∃ G : ℂ × ℂ → ℂ, AnalyticAt ℂ G 0 ∧
      (∀ᶠ z in 𝓝 (0 : ℂ × ℂ), F z=z.1^k * G z) ∧ ¬ ∀ᶠ y : ℂ in 𝓝 0, G (0,y)=0 := by
  obtain ⟨w,hnw⟩ := nonflat_line hF hn
  let l (t : ℂ) := t • w
  have al : AnalyticAt ℂ l 0 := analyticAt_id.smul analyticAt_const
  have l0 : l 0=0 := zero_smul _ _
  have af : AnalyticAt ℂ (fun t => F (l t)) 0 := hF.comp_of_eq al l0
  have nz : af.order≠⊤ := fun e => hnw (af.order_eq_top_iff.mp e)
  let m := af.order.toNat
  obtain ⟨k,_,G,hG,eq,alt⟩ := ChartDivision.radial_initial_through (v:=(0:ℂ)) hF (m+1)
  refine ⟨k,G,hG,eq,alt.resolve_left ?_⟩
  intro bad
  have g : AnalyticAt ℂ (fun t => w.1^k*G (l t)) 0 := analyticAt_const.fun_mul (hG.comp_of_eq al l0)
  have dle : (k:ℕ∞) ≤ af.order := af.natCast_le_order_iff.mpr
    ⟨_,g,by
      have ht : Tendsto l (𝓝 0) (𝓝 0) := l0 ▸ al.continuousAt.tendsto
      filter_upwards [ht.eventually eq] with t e
      rw [e]
      simp [l,mul_pow,mul_assoc]⟩
  rw [← ENat.coe_toNat nz] at dle
  have h : k ≤ m := ENat.coe_le_coe.mp dle
  omega

end MixedLoewner.Analytic.Gradient
