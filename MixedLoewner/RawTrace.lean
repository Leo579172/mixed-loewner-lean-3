import MixedLoewner.WeightedChart
import MixedLoewner.FittedComparison
import Mathlib.Analysis.Calculus.MeanValue

/-! # Vanishing vertical jets of a fitted raw angular profile -/
open Filter Set Complex MixedLoewner.RamifiedTrace
open scoped Topology
namespace MixedLoewner.Characteristic
noncomputable section

theorem line_vertical {F : ℂ → ℝ} {γ : ℝ → ℂ} (a : ℝ) (t : ℝ)
    (hγ : ∀ w, HasDerivAt γ (a • I) w) (hF : AnalyticAt ℝ F (γ t)) (j : ℕ) :
    iteratedDeriv j (F ∘ γ) t = a^j*verticalDerivs j F (γ t) := by
  induction j generalizing t with
  | zero => simp [verticalDerivs,directions]
  | succ j ih =>
    have heq : iteratedDeriv j (F ∘ γ) =ᶠ[𝓝 t] fun w => a^j*verticalDerivs j F (γ w) :=
      ((hγ t).continuousAt.tendsto.eventually hF.eventually_analyticAt).mono (fun w h => ih w h)
    have hV := (directions_analyticAt hF (List.replicate j I)).differentiableAt.hasFDerivAt
    have hder := ((hV.comp_hasDerivAt t (hγ t)).const_mul (a^j)).deriv
    change deriv (fun w => a^j*verticalDerivs j F (γ w)) t =
      a^j*fderiv ℝ (verticalDerivs j F) (γ t) (a • I) at hder
    rw [iteratedDeriv_succ,heq.deriv_eq,hder,ContinuousLinearMap.map_smul,smul_eq_mul,pow_succ]
    simp only [verticalDerivs,List.replicate_succ,directions]
    ring

theorem raw_boundary_zero_jets {F : ℂ → ℝ} {B : ℝ → ℝ} {G : ℝ × ℝ → ℝ} {d e s n : ℕ}
    (hF : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), 0 < z.1 → AnalyticAt ℝ F (polyChart B e s z))
    (hG : AnalyticAt ℝ G (0,0)) (hfit : Carries B e s n 0 F G)
    (traces : ∀ j < d, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j F (polyChart B e s (t,0)) = 0) :
    ∀ j < d, iteratedDeriv j (fun w => G (0,w)) 0 = 0 := by
  intro j hj
  have hl : ContinuousAt (fun t : ℝ => (t,(0:ℝ))) 0 := continuousAt_id.prodMk continuousAt_const
  have hFit' := (show ∀ᶠ z : ℝ × ℝ in (𝓝 (0:ℝ) ×ˢ 𝓝 (0:ℝ)), 0 < z.1 →
    F (polyChart B e s z) = z.1^n*G z by simpa only [Carries, nhds_prod_eq] using hfit).curry
  have hz : (fun t => RamifiedTrace.angularDerivative G j (t,0)) =ᶠ[𝓝[>] 0] (fun _ => 0) := by
    filter_upwards [nhdsWithin_le_nhds (hl.tendsto.eventually hF),
      nhdsWithin_le_nhds (hl.tendsto.eventually hG.eventually_analyticAt),
      nhdsWithin_le_nhds hFit',traces j hj,self_mem_nhdsWithin] with t hf hg heq htrace hpos
    let γ := fun w => polyChart B e s (t,w)
    have chain (w) : HasDerivAt γ (t^s • I) w := by
      have hscalar : HasDerivAt (fun w : ℝ => B t + t^s*w) (t^s) w := by
        simpa using (hasDerivAt_const w (B t)).add ((hasDerivAt_id w).const_mul (t^s))
      simpa [γ,polyChart] using (hasDerivAt_const w (t^e • (1:ℂ))).add (hscalar.smul_const I)
    have hs : AnalyticAt ℝ (fun w => G (t,w)) 0 := hg.comp (analyticAt_const.prod analyticAt_id)
    have eq' : F ∘ γ =ᶠ[𝓝 0] fun w => t^n*G (t,w) := heq.mono (fun w h => h hpos)
    have hh := eq'.iteratedDeriv_eq j
    rw [line_vertical (t^s) 0 chain (hf hpos), iteratedDeriv_const_mul hs.contDiffAt (t^n),htrace,mul_zero] at hh
    rw [RamifiedTrace.angularDerivative_slice hg j]
    exact (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ (ne_of_gt hpos))
  have ha := (RamifiedTrace.angularDerivative_analytic hG j).comp_of_eq
    (analyticAt_id.prod (analyticAt_const (v := (0:ℝ)))) rfl
  have h0 := (analytic_germ_of_right ha analyticAt_const hz).eq_of_nhds
  exact (RamifiedTrace.angularDerivative_slice hG j).symm.trans h0

theorem nonzero_dth_of_zero_jets {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) {d : ℕ}
    (jets : ∀ j < d, iteratedDeriv j f 0 = 0) (hn : ¬ (∀ᶠ w in 𝓝 0, f w = 0)) :
    ¬ (∀ᶠ w in 𝓝 0, iteratedDeriv d f w = 0) := by
  induction d with
  | zero => simpa using hn
  | succ d ih =>
    intro hz
    have hA : AnalyticAt ℝ (iteratedDeriv d f) 0 := by
      rw [iteratedDeriv_eq_iterate]; exact hf.iterated_deriv _
    have near := hA.eventually_analyticAt.and hz
    obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp near
    apply ih (fun j hj => jets j (hj.trans (Nat.lt_succ_self _)))
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hR] with t ht
    have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℝ) R).isPreconnected
      (fun u hu => (hball hu).1.differentiableAt.differentiableWithinAt)
      (fun u hu => by simpa only [iteratedDeriv_succ] using (hball hu).2) ht (Metric.mem_ball_self hR)
    exact hconst.trans (jets d (Nat.lt_succ_self _))

end
end MixedLoewner.Characteristic
