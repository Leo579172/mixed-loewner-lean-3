import MixedLoewner.HarmonicTailReduction

/-! Every value shift is realized by adding a real harmonic potential of
degree equal to the length of the mixed operator. -/
noncomputable section
open Complex
open scoped ComplexConjugate
namespace MixedLoewner.Analytic

/-- Additivity on globally analytic fields, which includes all polynomial
fields used by the finite-algebra and regular-value reductions. -/
theorem mixed_add_global (bs : List ℂ) {f g : ℂ→ℂ}
    (hf : ∀ z, AnalyticAt ℝ f z) (hg : ∀ z, AnalyticAt ℝ g z) :
    mixed bs (fun z=>f z+g z)=fun z=>mixed bs f z+mixed bs g z := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    funext z
    simp only [mixed,ih,factor,dz,dbar,
      fderiv_add (mixed_analyticAt (hf z) bs).differentiableAt (mixed_analyticAt (hg z) bs).differentiableAt,
      ContinuousLinearMap.add_apply]
    ring

private theorem constant_output (bs : List ℂ) (a : ℂ) :
    mixed bs (asComplex fun z : ℂ => (a*z^bs.length).re) =
    fun _ => (derivMult 0 bs.length/2:ℂ)*(a+bs.prod*conj a) := by
  have h : asComplex (fun z : ℂ => (a*z^bs.length).re)=harmonicModes (0+bs.length) (a/2) (conj a/2) := by
    funext z
    rw [asComplex,Complex.re_eq_add_conj]
    simp only [harmonicModes,zero_add,map_mul,map_pow]
    ring
  rw [h,mixed_harmonicModes]
  funext z
  simp only [harmonicModes,pow_zero,mul_one]
  ring

theorem exists_constant_harmonic_shift (bs : List ℂ) (hn : bs≠[]) (hb : ∀ b∈bs,‖b‖<1) (v : ℂ) :
    ∃ a : ℂ, ∀ U : ℂ→ℝ, (∀ z, AnalyticAt ℝ U z) →
      mixed bs (asComplex (fun z : ℂ=>U z+(a*z^bs.length).re)) =
        fun z=>mixed bs (asComplex U) z-v := by
  let q := bs.prod
  let t := (derivMult 0 bs.length/2 : ℂ)
  let h := 1-q*conj q
  have ht : t≠0 := div_ne_zero (by exact_mod_cast (derivMult_pos 0 bs.length).ne') (by norm_num)
  have hd : h≠0 := by
    intro hz
    have eq : q*conj q=1 := (sub_eq_zero.mp hz).symm
    have norms := congrArg (fun x : ℂ=>‖x‖) eq
    change ‖q*conj q‖=‖(1:ℂ)‖ at norms
    rw [norm_mul,norm_conj,norm_one] at norms
    have hq : ‖q‖<1 := prod_norm_lt_one bs hn hb
    nlinarith [norm_nonneg q]
  have hbar : conj h=h := by simp [h,mul_comm]
  let w := -v/t
  let a := (w-q*conj w)/h
  have identity : a+q*conj a=w := by
    simp only [a,map_div₀,map_sub,map_mul,conj_conj,hbar]
    field_simp
    dsimp [h]
    ring
  refine ⟨a,fun U hU=>?_⟩
  let g := asComplex (fun z : ℂ=>(a*z^bs.length).re)
  have hg (z : ℂ) : AnalyticAt ℝ g z :=
    (ofRealCLM.analyticAt _).comp ((reCLM.analyticAt _).comp (analyticAt_const.mul (analyticAt_id.pow _)))
  have rep : asComplex (fun z : ℂ=>U z+(a*z^bs.length).re) = fun z => asComplex U z+g z := by
    funext z; simp [asComplex,g]
  have analyticU (z : ℂ) : AnalyticAt ℝ (asComplex U) z := (ofRealCLM.analyticAt _).comp (hU z)
  rw [rep,mixed_add_global bs analyticU hg]
  funext z
  change _+mixed bs (asComplex fun z : ℂ=>(a*z^bs.length).re) z = _
  rw [constant_output]
  change _+t*(a+q*conj a)=_
  rw [identity]
  dsimp only [w]
  field_simp
  ring

end MixedLoewner.Analytic
