import MixedLoewner.AngularInputMultiplicity
import MixedLoewner.AngularSites
import MixedLoewner.ChebyshevJetSpace

/-! # All multiplicities in one rotated projective chart -/
noncomputable section
open Polynomial Complex Filter Set
open scoped Topology
namespace MixedLoewner.SlopeOperator
open Crossings

private theorem polynomial_analytic (P : ℝ[X]) (x : ℝ) : AnalyticAt ℝ P.eval x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.fun_add hq
  | monomial n a => simpa only [eval_monomial] using
      (analyticAt_const (𝕜:=ℝ) (v:=a) (x:=x)).fun_mul (analyticAt_id.pow n)

/-- The scalar jet in any nonsingular rotated slope chart. -/
theorem angularInput_slope_scalarJet {M : ℕ}
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℝ)
    (hn : angularInput P ≠ 0) (c t : ℝ) (hcos : Real.cos (t-c) ≠ 0) :
    ∃ J : ScalarJet (angularInput P) t,
      J.order = (inputSlope P (angle c)).rootMultiplicity (Real.tan (t-c)) := by
  let Q := inputSlope P (angle c)
  let v := Real.tan (t-c)
  let r := Q.rootMultiplicity v
  obtain ⟨B,eq,hb⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (inputSlope_ne_zero_of_angular P hn c) v
  have hB : B.eval v ≠ 0 := fun ez => hb (Polynomial.dvd_iff_isRoot.mpr ez)
  let f := fun x : ℝ => Real.tan (x-c)
  let g := fun x : ℝ => f x-v
  let C := fun x : ℝ => Real.cos (x-c)^M
  have g0 : g t = 0 := by simp [g,f,v]
  have hf : AnalyticAt ℝ f t := by
    have ht : AnalyticAt ℝ Real.tan (t-c) := by
      rw [show Real.tan=Real.sin/Real.cos from funext Real.tan_eq_sin_div_cos]
      exact Real.contDiff_sin.contDiffAt.analyticAt.div Real.contDiff_cos.contDiffAt.analyticAt hcos
    exact ht.comp_of_eq (f:=fun x : ℝ=>x-c) (analyticAt_id.sub analyticAt_const) rfl
  have hg : AnalyticAt ℝ g t := hf.sub analyticAt_const
  have hd : deriv g t = 1/(Real.cos (t-c))^2 := by
    have h := (((Real.hasDerivAt_tan hcos).comp (h:=fun x : ℝ=>x-c) t
      ((hasDerivAt_id t).sub_const c)).sub_const v).deriv
    simpa [g,f,Function.comp_def] using h
  obtain ⟨V,hV⟩ := (show AnalyticAt ℝ g t from hg)
  have hv := hV.has_fpower_series_dslope_fslope.analyticAt
  let U := fun x => C x*dslope g t x^r*B.eval (f x)
  have hC : AnalyticAt ℝ C t := (Real.contDiff_cos.contDiffAt.analyticAt.comp
    (f:=fun x : ℝ=>x-c) (analyticAt_id.sub analyticAt_const)).pow M
  have hU : AnalyticAt ℝ U t := (hC.mul (hv.pow r)).mul ((polynomial_analytic B _).comp hf)
  have nz : U t ≠ 0 := by
    dsimp only [U,C]
    rw [dslope_same,hd]
    exact mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ hcos)
        (pow_ne_zero _ (one_div_ne_zero (pow_ne_zero _ hcos)))) hB
  let J : ScalarJet (angularInput P) t := {
    order := r
    unit := U
    regular := hU
    nonzero := nz
    expansion := by
      have hc : Continuous (fun x : ℝ=>Real.cos (x-c)) :=
        Real.continuous_cos.comp (continuous_id.sub continuous_const)
      filter_upwards [hc.continuousAt.tendsto.eventually_ne hcos] with x hx
      rw [angularInput_centered P c x hx]
      change C x*Q.eval (f x)=(x-t)^r*U x
      have hxg : (x-t)*dslope g t x=g x := by
        simpa only [smul_eq_mul,g0,sub_zero] using sub_smul_dslope g t x
      have e : Q.eval (f x)=(g x)^r*B.eval (f x) := by
        conv_lhs => rw [eq]
        simp only [eval_mul,eval_pow,eval_sub,eval_X,eval_C]
        rfl
      rw [e]
      dsimp only [U]
      rw [←hxg,mul_pow]
      ring }
  exact ⟨J,rfl⟩

/-- Prescribed zero jets give lower bounds on the corresponding ordinary
polynomial root multiplicities. -/
theorem zeroJet_le_inputSlope_rootMultiplicity {M : ℕ}
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℝ)
    (hn : angularInput P ≠ 0) (c t : ℝ) (hcos : Real.cos (t-c) ≠ 0)
    (m : ℕ) (hz : Analytic.ZeroJet (angularInput P) t m) :
    m ≤ (inputSlope P (angle c)).rootMultiplicity (Real.tan (t-c)) := by
  obtain ⟨J,hJ⟩ := angularInput_slope_scalarJet P hn c t hcos
  by_contra hlt
  have ho : J.order < m := by omega
  have h := J.hasOrder_jet.1.2
  apply h
  simp only [TaylorToeplitz.jet,hz J.order ho,zero_div]

end MixedLoewner.SlopeOperator
