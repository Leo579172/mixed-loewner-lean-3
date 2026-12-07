import MixedLoewner.TerminalQuotientChain
import MixedLoewner.OneOrderFractionalGrowth
import MixedLoewner.AngularSites

/-! # The terminal zero-order cap, Corollary 13.3

Kernel interpolation removes the initial jet of a homogeneous input.
The monic equation then lifts a high-order terminal zero to a zero of
order greater than the homogeneous degree, which is impossible.
-/
noncomputable section
open Polynomial Complex Filter Set
open scoped Topology
namespace MixedLoewner.SlopeOperator
open AngularSubresultant Crossings TaylorToeplitz
open private angularInput_analytic from MixedLoewner.AngularPolynomialKernel

/-- A globally nonzero analytic function has a finite scalar jet everywhere. -/
theorem global_scalar_jet {f : ℝ → ℝ} (hf : ∀ t, AnalyticAt ℝ f t)
    (hn : f ≠ 0) (t : ℝ) : Nonempty (ScalarJet f t) := by
  have hex : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨x,hx⟩ := hex
  have ha : AnalyticOnNhd ℝ f univ := fun t _ => hf t
  apply exists_scalar_jet (hf t)
  apply ha.order_ne_top_of_isPreconnected isPreconnected_univ (mem_univ x) (mem_univ t)
  rw [(hf x).order_eq_zero_iff.mpr hx]
  simp

/-- The vanishing order in any real direction is at most the homogeneous degree. -/
theorem angularInput_order_le_degree {M : ℕ}
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℝ)
    (hn : angularInput P ≠ 0) (t : ℝ) : (scalarData (angularInput P) t).1 ≤ M := by
  rw [angularInput_order_eq_rootMultiplicity P hn t]
  rw [←Polynomial.count_roots]
  exact ((Multiset.count_le_card 0 (inputSlope P (angle t)).roots).trans
    (inputSlope P (angle t)).card_roots').trans (Analytic.natDegree_inputSlope_le P (angle t))

/-- More than M zero initial derivatives annihilate a homogeneous degree-M
angular polynomial. -/
theorem angularInput_zero_of_jets {M : ℕ}
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℝ) (t : ℝ)
    (hj : ∀ j ≤ M, iteratedDeriv j (angularInput P) t = 0) : angularInput P = 0 := by
  by_contra hn
  obtain ⟨J⟩ := global_scalar_jet (angularInput_analytic P) hn t
  have ho : J.order ≤ M := by
    simpa only [J.data] using angularInput_order_le_degree P hn t
  have nz := J.hasOrder_jet.1.2
  apply nz
  simp only [jet,hj J.order ho,zero_div]

/-- The terminal output order is at most n-s=2N-1, including singular
output directions.  All hypotheses about Q are supplied by the actual
prefix factorization in `physical_angular_quotient_chain`. -/
theorem physical_terminal_order_bound (b : ℂ) (bs : List ℂ)
    (hb : ∀ a ∈ b::bs, ‖a‖ < 1) (m : ℕ) (hm : m < bs.length)
    (D : PrefixFactorization (bs.length-m) m
      (normalizedPolarRows (b::bs) m).1 (angularCompanion (b::bs) m) (2*Real.pi))
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin (m+(b::bs).length) => ℂ) ℝ)
    (hn : applyRow (bs.length-m) D.terminal (angularInput P) ≠ 0) (t : ℝ) :
    (scalarData (applyRow (bs.length-m) D.terminal (angularInput P)) t).1 ≤ 2*(m+1)-1 := by
  let s := bs.length-m
  let M := m+(b::bs).length
  let g := angularInput P
  let h := applyRow s D.terminal g
  have hg : ∀ x, AnalyticAt ℝ g x := angularInput_analytic P
  have hh : ∀ x, AnalyticAt ℝ h x := fun x => applyRow_regular _ (D.terminalRegular x) (hg x)
  have common : commonKernel bs.length (normalizedPolarRows (b::bs) m).1 (angularCompanion (b::bs) m) =
      analyticKernel s D.terminal := by
    simpa only [s,Nat.sub_add_cancel hm.le] using D.commonKernel_eq
  have dim : s ≤ Module.finrank ℝ (analyticKernel s D.terminal) := by
    rw [←common]
    simpa only [s,List.length_cons,Nat.add_sub_add_right] using physical_angular_common_kernel_dimension b bs hb m
  have surj := kernelJet_surjective_of_finrank (congrFun D.terminalHead t) (D.terminalRegular t)
    D.terminalBound dim
  obtain ⟨v,hv⟩ := surj (fun j : Fin s => iteratedDeriv j g t)
  obtain ⟨F,hF,eF⟩ := angular_terminal_kernel_polynomial b bs hb m hm D.terminal D.terminalHead
    D.terminalRegular D.terminalBound common v.val v.property
  let A := P - homogeneousPolynomialForm M F
  let f := angularInput A
  have ef : f = g-v.val := by
    funext x
    change P (fun _ => angle x) - (homogeneousPolynomialForm M F) (fun _ => angle x) =
      g x-v.val x
    rw [←congrFun eF x]
    rfl
  have hf : ∀ x, AnalyticAt ℝ f x := angularInput_analytic A
  have initial (j : ℕ) (hj : j < s) : iteratedDeriv j f t = 0 := by
    rw [ef,iteratedDeriv_sub (hg t).contDiffAt (v.property.1 t).contDiffAt]
    have he := congrFun hv ⟨j,hj⟩
    change iteratedDeriv j v.val t = iteratedDeriv j g t at he
    rw [he,sub_self]
  have out : applyRow s D.terminal f = h := by
    rw [ef,applyRow_input_sub _ _ hg v.property.1,v.property.2,sub_zero]
  have fn : f ≠ 0 := by
    intro hf0
    apply hn
    change h = 0
    rw [←out,hf0]
    funext x
    simp [applyRow]
  obtain ⟨J⟩ := global_scalar_jet hh hn t
  have goalOrder : J.order ≤ 2*(m+1)-1 := by
    by_contra hlarge
    have zeros (j : ℕ) (hj : j < J.order) : iteratedDeriv j h t = 0 := by
      have he := J.hasOrder_jet.1.1 j hj
      simp only [jet,_root_.div_eq_zero_iff] at he
      exact he.resolve_right (by positivity)
    have lift := monic_lift_zero_jets (r:=J.order) (congrFun D.terminalHead t) (D.terminalRegular t)
      D.terminalBound (hf t) initial (by
        intro j hj
        change iteratedDeriv j (applyRow s D.terminal f) t = 0
        rw [out]
        exact zeros j hj)
    have cap : f = 0 := angularInput_zero_of_jets A t (fun j hj => lift j (by
      dsimp [M,s] at *
      omega))
    exact fn cap
  change (scalarData h t).1 ≤ 2*(m+1)-1
  simpa only [J.data] using goalOrder

end MixedLoewner.SlopeOperator
