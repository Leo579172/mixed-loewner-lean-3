import MixedLoewner.ChartDivision
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness

/-! # Continuation of a normalized profile along the real exceptional line

A polynomial boundary profile measured near one slope determines the same
boundary at every finite real slope. Only the unscaled field needs to be
jointly real analytic near each point of the exceptional line.
-/
noncomputable section
open Filter Set Polynomial
open scoped Topology
namespace MixedLoewner.Characteristic

private theorem radial_right (v : ℝ) :
    Tendsto (fun t : ℝ => (t,v)) (𝓝[>] 0) (𝓝 (0,v)) :=
  (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds

private theorem boundary_right_eq {f g : ℝ×ℝ → ℝ} {v : ℝ} (hf : AnalyticAt ℝ f (0,v))
    (hg : AnalyticAt ℝ g (0,v)) (h : ∀ᶠ z : ℝ×ℝ in 𝓝 (0,v), 0<z.1 → f z=g z) :
    (fun a => f (0,a)) =ᶠ[𝓝 v] (fun a => g (0,a)) := by
  have mov : Tendsto (fun a : ℝ => ((0,a):ℝ×ℝ)) (𝓝 v) (𝓝 (0,v)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [mov.eventually hf.eventually_analyticAt,mov.eventually hg.eventually_analyticAt,
    mov.eventually (eventually_eventually_nhds.mpr h)] with a ha hb he
  apply tendsto_nhds_unique_of_eventuallyEq (ha.continuousAt.tendsto.comp (radial_right a))
    (hb.continuousAt.tendsto.comp (radial_right a))
  filter_upwards [(radial_right a).eventually he,self_mem_nhdsWithin] with t ht hz
  exact ht hz

/-- Gluing analytic quotients is canonical by uniqueness off the divisor.
This provides one function on the full line although the radii of convergence
can vary with the slope. -/
theorem divide_along_line {f : ℝ×ℝ → ℝ} (hf : ∀ v : ℝ, AnalyticAt ℝ f (0,v))
    (hzero : ∀ v : ℝ, f (0,v)=0) : ∃ g : ℝ×ℝ → ℝ, ∀ v : ℝ,
      AnalyticAt ℝ g (0,v) ∧ ∀ᶠ z : ℝ×ℝ in 𝓝 (0,v), f z=z.1*g z := by
  classical
  choose Q ha he using fun v => ChartDivision.exists_analytic_divide_of_boundary_zero (hf v) (Eventually.of_forall hzero)
  let g (z : ℝ×ℝ) := if z.1=0 then Q z.2 (0,z.2) else f z/z.1
  refine ⟨g,fun v => ?_⟩
  have hg : g =ᶠ[𝓝 (0,v)] Q v := by
    filter_upwards [(ha v).eventually_analyticAt,eventually_eventually_nhds.mpr (he v)] with z hz heq
    obtain ⟨t,a⟩ := z
    by_cases ht : t=0
    · subst t
      have local_eq : ∀ᶠ w : ℝ×ℝ in 𝓝 (0,a), 0<w.1 → Q a w=Q v w := by
        filter_upwards [he a,heq] with w h1 h2 hp
        exact mul_left_cancel₀ hp.ne' (h1.symm.trans h2)
      simpa [g] using (boundary_right_eq (ha a) hz local_eq).eq_of_nhds
    · change (if t=0 then _ else f (t,a)/t)=_
      rw [if_neg ht,div_eq_iff ht,heq.self_of_nhds,mul_comm]
  exact ⟨(ha v).congr hg.symm,(he v).congr (hg.mono fun z h => by rw [h])⟩

/-- A local factorization on t>0 fixes the divisibility exponent along the
entire exceptional line, and its local boundary values are preserved. -/
theorem extend_divisor_factor (m : ℕ) {f S : ℝ×ℝ → ℝ} {v₀ : ℝ}
    (hf : ∀ v : ℝ, AnalyticAt ℝ f (0,v)) (hS : AnalyticAt ℝ S (0,v₀))
    (he : ∀ᶠ z : ℝ×ℝ in 𝓝 (0,v₀), 0<z.1 → f z=z.1^m*S z) :
    ∃ G : ℝ×ℝ → ℝ, (∀ v : ℝ, AnalyticAt ℝ G (0,v) ∧ ∀ᶠ z : ℝ×ℝ in 𝓝 (0,v), f z=z.1^m*G z) ∧
      (fun v => G (0,v)) =ᶠ[𝓝 v₀] (fun v => S (0,v)) := by
  induction m generalizing f with
  | zero =>
    exact ⟨f,fun v => ⟨hf v,by simp⟩,boundary_right_eq (hf _) hS (by simpa using he)⟩
  | succ m ih =>
    have aux : AnalyticAt ℝ (fun z : ℝ×ℝ => z.1^(m+1)*S z) (0,v₀) := (analyticAt_fst.pow _).mul hS
    have eq0 : (fun a : ℝ => f (0,a)) =ᶠ[𝓝 v₀] (fun _ => 0) := by
      simpa using boundary_right_eq (hf _) aux he
    have hab : AnalyticOnNhd ℝ (fun a : ℝ => f (0,a)) univ :=
      fun v _ => (hf v).comp (analyticAt_const.prod analyticAt_id)
    have all0 := hab.eq_of_eventuallyEq analyticOnNhd_const eq0
    obtain ⟨Q,hQ⟩ := divide_along_line hf (fun a => congrFun all0 a)
    obtain ⟨G,hG,hG0⟩ := ih (f:=Q) (fun v => (hQ v).1) (by
      filter_upwards [he,(hQ v₀).2] with z hz hq hp
      apply mul_left_cancel₀ hp.ne'
      rw [←hq,hz hp,pow_succ',mul_assoc])
    refine ⟨G,fun v => ⟨(hG v).1,?_⟩,hG0⟩
    filter_upwards [(hQ v).2,(hG v).2] with z hz hq
    rw [hz,hq,pow_succ',mul_assoc]

/-- The continued boundary is identified with the same polynomial on all
real slopes by the real analytic identity theorem. -/
theorem continue_polynomial_profile (m : ℕ) {f S : ℝ×ℝ → ℝ} {v₀ : ℝ} (Q : ℝ[X])
    (hf : ∀ v : ℝ, AnalyticAt ℝ f (0,v)) (hS : AnalyticAt ℝ S (0,v₀))
    (he : ∀ᶠ z : ℝ×ℝ in 𝓝 (0,v₀), 0<z.1 → f z=z.1^m*S z)
    (hs0 : (fun v : ℝ => S (0,v)) =ᶠ[𝓝 v₀] Q.eval) :
    ∃ G : ℝ×ℝ → ℝ, ∀ v : ℝ, AnalyticAt ℝ G (0,v) ∧ G (0,v)=Q.eval v ∧
      ∀ᶠ z : ℝ×ℝ in 𝓝 (0,v), f z=z.1^m*G z := by
  obtain ⟨G,hg,h0⟩ := extend_divisor_factor m hf hS he
  have ag : AnalyticOnNhd ℝ (fun a : ℝ => G (0,a)) univ :=
    fun v _ => (hg v).1.comp (analyticAt_const.prod analyticAt_id)
  have eqv := ag.eq_of_eventuallyEq (AnalyticOnNhd.eval_polynomial Q) (h0.trans hs0)
  exact ⟨G,fun v => ⟨(hg v).1,congrFun eqv v,(hg v).2⟩⟩

end MixedLoewner.Characteristic
