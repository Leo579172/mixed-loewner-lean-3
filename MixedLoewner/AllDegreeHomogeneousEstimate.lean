import MixedLoewner.LowDegreeRootFreeAssembly
import MixedLoewner.WeightedRolle

/-! # The strengthened homogeneous estimate in every degree

This closes §15 of the updated paper. The low-degree terminal operator,
its actual Chebyshev kernel, the weighted relative Rolle theorem, and the
positive quotient winding estimate are combined without additional premises.
-/
noncomputable section
open Set Filter Real Complex
open scoped Topology BigOperators
namespace MixedLoewner.Analytic
open SlopeOperator AngularSubresultant Crossings

/-- The low-degree strengthened homogeneous estimate, with the actual
effective output and arbitrary real angular zeros. -/
theorem homogeneousTangentEstimate_low {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (b : ℂ) (bs : List ℂ) (hb : ∀a∈b::bs, ‖a‖<1)
    (e : ℕ) (helow : e<bs.length)
    (he : EffectiveDegree p (b::bs) (e+(b::bs).length)) :
    HomogeneousTangentEstimate p (b::bs) e := by
  obtain ⟨D⟩ := physical_angular_quotient_chain b bs hb e helow
  apply homogeneousTangentEstimate_of_terminal_rootfree_credit b bs hb e helow D he
  dsimp only
  let g := angularInput (p (e+(b::bs).length))
  have hg (t : ℝ) : AnalyticAt ℝ g t :=
    (p (e+(b::bs).length)).analyticAt.comp (analyticAt_pi_iff.mpr fun _=>angle_analytic t)
  have hn : applyRow (bs.length-e) D.terminal g≠0 :=
    effective_terminal_ne_zero b bs hb e helow D he
  intro a G H ga ha hG hH
  have bound := weighted_rolle_anchored (e+1) (bs.length-e) (by omega) (by omega)
    D.terminal D.terminalHead D.terminalBound D.terminalRegular π pi_pos
    (physical_terminal_pi_periodic b bs hb e helow D)
    (physicalTerminalKernelBasis b bs hb e helow D)
    (physical_terminal_chebyshev b bs hb e helow D)
    (physical_terminal_kernel_monodromy b bs hb e helow D)
    g hg (physical_terminal_input_monodromy b bs e helow (p (e+(b::bs).length)))
    hn (physical_terminal_order_bound b bs hb e helow D (p (e+(b::bs).length)) hn)
    a ga ha G H hG hH
  have order : e+1+(bs.length-e)=(b::bs).length := by simp only [List.length_cons]; omega
  simpa only [order] using bound

/-- Both degree ranges of the strengthened homogeneous theorem. -/
theorem homogeneousTangentEstimate_all {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (b : ℂ) (bs : List ℂ) (hb : ∀a∈b::bs, ‖a‖<1)
    (e : ℕ) (he : EffectiveDegree p (b::bs) (e+(b::bs).length)) :
    HomogeneousTangentEstimate p (b::bs) e := by
  by_cases high : bs.length≤e
  · exact homogeneousTangentEstimate_high b bs hb e high he
  · exact homogeneousTangentEstimate_low b bs hb e (by omega) he

end MixedLoewner.Analytic
