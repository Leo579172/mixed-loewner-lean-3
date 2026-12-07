import MixedLoewner.PeriodicZeroCreditTransfer
import MixedLoewner.TerminalMonodromy

/-! # Assembly of the low-degree homogeneous estimate

The terminal quotient winding is already an unconditional theorem about the
actual physical operator. This module performs the final comparison once
the relative weighted Rolle inequality has been proved for that terminal
operator on one projective period.
-/
noncomputable section
open Set Filter Real Complex
open scoped Topology BigOperators
namespace MixedLoewner.Analytic
open SlopeOperator AngularSubresultant Crossings

theorem homogeneousTangentEstimate_of_terminal_half_credit
    {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1)
    (e : ℕ) (helow : e<bs.length)
    (D : PrefixFactorization (bs.length-e) e (normalizedPolarRows (b::bs) e).1
      (angularCompanion (b::bs) e) (2*Real.pi))
    (he : EffectiveDegree p (b::bs) (e+(b::bs).length))
    (half :
      let f := angularInput (p (e+(b::bs).length))
      let h := applyRow (bs.length-e) D.terminal f
      ∀a (S H : Finset ℝ),
        (∀t,t∈S ↔ t∈Ico a (a+π) ∧ f t=0) →
        (∀t,t∈H ↔ t∈Ico a (a+π) ∧ h t=0) →
        ∑t∈S,tangentCredit (b::bs).length (scalarData f t).1 ≤
          ∑t∈H,tangentCredit (e+1) (scalarData h t).1) :
    HomogeneousTangentEstimate p (b::bs) e := by
  let f := angularInput (p (e+(b::bs).length))
  let h := applyRow (bs.length-e) D.terminal f
  have af (t : ℝ) : AnalyticAt ℝ f t :=
    (p (e+(b::bs).length)).analyticAt.comp (analyticAt_pi_iff.mpr fun _=>angle_analytic t)
  have ah (t : ℝ) : AnalyticAt ℝ h t :=
    applyRow_regular _ (D.terminalRegular t) (af t)
  have pf : Function.Periodic f (2*π) := by
    intro t
    simp [f,angularInput,angle,Real.cos_add_two_pi,Real.sin_add_two_pi]
  have fn : f≠0 := effective_input_angle_ne_zero he
  have hn : h≠0 := effective_terminal_ne_zero b bs hb e helow D he
  filter_upwards [effective_terminal_multiplicity_bound b bs hb e helow D he,
    analytic_avoid_zero af fn 0,analytic_avoid_zero ah hn 0] with s hs hsf hsh
  obtain ⟨H,mH,bound⟩ := hs
  obtain ⟨S,mS⟩ := analytic_shifted_zero_set af pf s hsf
  have comp := full_period_credit_of_half f h
    (fun t=>tangentCredit (b::bs).length (scalarData f t).1)
    (fun t=>tangentCredit (e+1) (scalarData h t).1)
    pi_pos half s hsf hsh S H mS mH
  exact ⟨S,mS,comp.trans bound⟩

end MixedLoewner.Analytic
