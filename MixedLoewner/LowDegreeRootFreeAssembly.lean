import MixedLoewner.LowDegreeHomogeneousEstimate
import MixedLoewner.TerminalKernelBasis
import MixedLoewner.TerminalKernelChebyshev
import MixedLoewner.ScalarMonodromy

/-! # Final low-degree assembly from a regular-cut weighted Rolle estimate

All monodromy, finite-jet, periodic-weight, and cut-rotation hypotheses are
proved for the actual terminal operator. Only the regular-cut instance of
the weighted relative Rolle theorem remains to be supplied by its theorem.
-/
noncomputable section
open Set Filter Real Complex
open scoped Topology BigOperators
namespace MixedLoewner.SlopeOperator
open AngularSubresultant Analytic

theorem physical_terminal_chebyshev (b : ℂ) (bs : List ℂ)
    (hb : ∀a∈b::bs, ‖a‖<1) (e : ℕ) (helow : e<bs.length)
    (D : PrefixFactorization (bs.length-e) e (normalizedPolarRows (b::bs) e).1
      (angularCompanion (b::bs) e) (2*Real.pi)) :
    ChebyshevJetBound (analyticKernel (bs.length-e) D.terminal) (bs.length-e) π := by
  apply angular_terminal_kernel_chebyshev b bs hb e helow D.terminal D.terminalHead
    D.terminalRegular D.terminalBound
  simpa only [Nat.sub_add_cancel helow.le] using D.commonKernel_eq

end MixedLoewner.SlopeOperator

namespace MixedLoewner.Analytic
open SlopeOperator AngularSubresultant Crossings

theorem homogeneousTangentEstimate_of_terminal_rootfree_credit
    {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (b : ℂ) (bs : List ℂ) (hb : ∀a∈b::bs, ‖a‖<1)
    (e : ℕ) (helow : e<bs.length)
    (D : PrefixFactorization (bs.length-e) e (normalizedPolarRows (b::bs) e).1
      (angularCompanion (b::bs) e) (2*Real.pi))
    (he : EffectiveDegree p (b::bs) (e+(b::bs).length))
    (rootfree :
      let f := angularInput (p (e+(b::bs).length))
      let h := applyRow (bs.length-e) D.terminal f
      ∀a (S H : Finset ℝ), f a≠0 → h a≠0 →
        (∀t,t∈S ↔ t∈Ico a (a+π) ∧ f t=0) →
        (∀t,t∈H ↔ t∈Ico a (a+π) ∧ h t=0) →
        ∑t∈S,tangentCredit (b::bs).length (scalarData f t).1 ≤
          ∑t∈H,tangentCredit (e+1) (scalarData h t).1) :
    HomogeneousTangentEstimate p (b::bs) e := by
  let f := angularInput (p (e+(b::bs).length))
  let h := applyRow (bs.length-e) D.terminal f
  let σ : ℝ := (-1)^(bs.length-e-1)
  have hσ : σ≠0 := pow_ne_zero _ (by norm_num)
  have af (t : ℝ) : AnalyticAt ℝ f t :=
    (p (e+(b::bs).length)).analyticAt.comp (analyticAt_pi_iff.mpr fun _=>angle_analytic t)
  have ah (t : ℝ) : AnalyticAt ℝ h t :=
    applyRow_regular _ (D.terminalRegular t) (af t)
  have fn : f≠0 := effective_input_angle_ne_zero he
  have hn : h≠0 := effective_terminal_ne_zero b bs hb e helow D he
  have jf := global_scalar_jet af fn
  have jh := global_scalar_jet ah hn
  have pf (t : ℝ) : f (t+π)=σ*f t :=
    physical_terminal_input_monodromy b bs e helow (p (e+(b::bs).length)) t
  have sign : (-1:ℝ)^(e+(b::bs).length)=σ := by
    have ex : e+(b::bs).length=(bs.length-e-1)+2*(e+1) := by simp only [List.length_cons]; omega
    rw [ex,pow_add,pow_mul]
    norm_num [σ]
  have ph (t : ℝ) : h (t+π)=σ*h t := by
    simpa only [sign] using physical_terminal_output_monodromy b bs hb e helow D
      (p (e+(b::bs).length)) t
  apply homogeneousTangentEstimate_of_terminal_half_credit b bs hb e helow D he
  exact period_credit_of_rootfree f h
    (fun t=>tangentCredit (b::bs).length (scalarData f t).1)
    (fun t=>tangentCredit (e+1) (scalarData h t).1)
    pi_pos (signed_period_zero_iff f hσ pf) (signed_period_zero_iff h hσ ph)
    (scalar_credit_periodic jf hσ pf _) (scalar_credit_periodic jh hσ ph _) rootfree

end MixedLoewner.Analytic
