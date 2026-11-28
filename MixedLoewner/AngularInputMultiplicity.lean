import MixedLoewner.HomogeneousAngularChain
import MixedLoewner.PhysicalPeriodicProfiles
import MixedLoewner.AngularWindingTerms

/-! Angular vanishing orders of the real homogeneous input are exactly its
ordinary univariate polynomial root multiplicities in the rotated slope chart. -/
noncomputable section
open Complex Polynomial Filter Set
open scoped Topology
namespace MixedLoewner.SlopeOperator
open Crossings

private theorem analyticEval' (P : ℝ[X]) (x : ℝ) : AnalyticAt ℝ P.eval x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.fun_add hq
  | monomial n a => simpa only [eval_monomial] using
      (analyticAt_const (𝕜:=ℝ) (v:=a) (x:=x)).fun_mul (analyticAt_id.pow n)

theorem angularInput_centered {M : ℕ} (P : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℝ)
    (c t : ℝ) (hc : Real.cos (t-c)≠0) :
    angularInput P t=Real.cos (t-c)^M*(inputSlope P (angle c)).eval (Real.tan (t-c)) := by
  have v := unit_input P (angle c) hc
  rw [←angle_add,add_sub_cancel] at v
  apply Complex.ofReal_injective
  simpa only [gauge,pow_zero,one_mul] using v.symm

theorem inputSlope_ne_zero_of_angular {M : ℕ} (P : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℝ)
    (hn : angularInput P≠0) (c : ℝ) : inputSlope P (angle c)≠0 := by
  intro eq
  have hf (t : ℝ) : AnalyticAt ℝ (angularInput P) t :=
    P.analyticAt.comp (analyticAt_pi_iff.mpr fun _=>angle_analytic t)
  have ca : Continuous (fun t : ℝ=>Real.cos (t-c)) := Real.continuous_cos.comp (continuous_id.sub continuous_const)
  have hcos : Real.cos (c-c)≠0 := by simp
  have he : angularInput P =ᶠ[𝓝 c] 0 := by
    filter_upwards [ca.continuousAt.tendsto.eventually_ne hcos] with t ht
    simp [angularInput_centered P c t ht,eq]
  have ha : AnalyticOnNhd ℝ (angularInput P) univ := fun t _=>hf t
  have hz := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ c) he
  exact hn (funext fun x=>hz (mem_univ x))

/-- This is the multiplicity of the real tangent line perpendicular to
the coordinate direction (-sin c,cos c). It is computed after rotation by c. -/
theorem angularInput_order_eq_rootMultiplicity {M : ℕ}
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℝ) (hn : angularInput P≠0) (c : ℝ) :
    (scalarData (angularInput P) c).1 = (inputSlope P (angle c)).rootMultiplicity 0 := by
  let Q := inputSlope P (angle c)
  let r := Q.rootMultiplicity 0
  obtain ⟨B,eq,hb⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (inputSlope_ne_zero_of_angular P hn c) 0
  have hB : B.eval 0≠0 := fun ez=>hb (Polynomial.dvd_iff_isRoot.mpr ez)
  let g := fun x : ℝ => Real.tan (x-c)
  let C := fun x : ℝ => Real.cos (x-c)^M
  have g0 : g c=0 := by simp [g]
  have hcos : Real.cos (c-c)≠0 := by simp
  have hg : AnalyticAt ℝ g c := by
    have ht : AnalyticAt ℝ Real.tan (c-c) := by
      rw [show Real.tan=Real.sin/Real.cos from funext Real.tan_eq_sin_div_cos]
      exact Real.contDiff_sin.contDiffAt.analyticAt.div Real.contDiff_cos.contDiffAt.analyticAt hcos
    exact ht.comp_of_eq (f:=fun x : ℝ=>x-c) (analyticAt_id.sub analyticAt_const) rfl
  have hd : deriv g c=1 := by
    have h := ((Real.hasDerivAt_tan hcos).comp (h:=fun x : ℝ=>x-c) c ((hasDerivAt_id c).sub_const c)).deriv
    simpa [g,Function.comp_def] using h
  obtain ⟨V,hV⟩ := (show AnalyticAt ℝ g c from hg)
  have hv := hV.has_fpower_series_dslope_fslope.analyticAt
  let U := fun x => C x*dslope g c x^r*B.eval (g x)
  have hC : AnalyticAt ℝ C c := ((Real.contDiff_cos.contDiffAt.analyticAt.comp
    (f:=fun t : ℝ=>t-c) (analyticAt_id.sub analyticAt_const)).pow M)
  have hU : AnalyticAt ℝ U c := (hC.mul (hv.pow r)).mul ((analyticEval' B _).comp hg)
  have nz : U c≠0 := by simpa [U,C,dslope_same,hd,g0] using hB
  let J : ScalarJet (angularInput P) c := {
    order := r
    unit := U
    regular := hU
    nonzero := nz
    expansion := by
      have hc : Continuous (fun t : ℝ=>Real.cos (t-c)) := Real.continuous_cos.comp (continuous_id.sub continuous_const)
      filter_upwards [hc.continuousAt.tendsto.eventually_ne hcos] with x hx
      rw [angularInput_centered P c x hx]
      change C x*Q.eval (g x)=(x-c)^r*U x
      have hxg : (x-c)*dslope g c x=g x := by simpa only [smul_eq_mul,g0,sub_zero] using sub_smul_dslope g c x
      have e : Q.eval (g x)=(g x)^r*B.eval (g x) := by
        conv_lhs => rw [eq]
        simp [r]
      rw [e]
      simp only [U]
      rw [←hxg,mul_pow]; ring }
  exact congrArg Prod.fst J.data

end MixedLoewner.SlopeOperator
