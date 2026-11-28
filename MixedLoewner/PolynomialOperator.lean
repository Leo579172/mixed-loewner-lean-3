import MixedLoewner.RepeatedSheets
import MixedLoewner.FiniteDetermination

/-! Symbolic action of the actual mixed Wirtinger operator on arbitrary finite
Cartesian polynomials. Zero monomials and repeated degrees are allowed. -/
noncomputable section
open Complex
namespace MixedLoewner.CartesianPolynomial
open Analytic
abbrev Term := ℂ × ℕ × ℕ

def xpos : ℂ →L[ℝ] ℂ := ofRealCLM.comp reCLM
def ypos : ℂ →L[ℝ] ℂ := ofRealCLM.comp imCLM

def term (s : Term) (z : ℂ) := s.1 * (xpos z)^s.2.1 * (ypos z)^s.2.2

def value (s : List Term) (z : ℂ) := (s.map (term · z)).sum

def lift (a : List (ℝ × ℕ × ℕ)) : List Term := a.map fun t => ((t.1:ℂ),t.2)

theorem value_lift (a : List (ℝ × ℕ × ℕ)) : value (lift a) = asComplex (polynomialInput a) := by
  funext z
  induction a with
  | nil => simp [lift,value,asComplex,polynomialInput]
  | cons a l ih =>
    simpa [value,lift,term,asComplex,polynomialInput,xpos,ypos] using
      congrArg (fun q : ℂ => ((a.1:ℂ)*z.re^a.2.1*z.im^a.2.2)+q) ih

def differentiate (β : ℂ) (s : Term) : List Term :=
  [(s.1*(s.2.1:ℂ)*((1+β)/2),s.2.1-1,s.2.2),
   (s.1*(s.2.2:ℂ)*((β-1)*I/2),s.2.1,s.2.2-1)]

private theorem factor_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (β : ℂ) :
    factor β (fun w => f w+g w) z = factor β f z + factor β g z := by
  simp only [factor,dz,dbar,fderiv_add hf hg,ContinuousLinearMap.add_apply]
  ring

private theorem fpow (β : ℂ) (A : ℂ →L[ℝ] ℂ) (n : ℕ) (z : ℂ) :
    factor β (fun z => (A z)^n) z = (n:ℂ)*(A z)^(n-1)*factor β A z := by
  cases n with
  | zero => simp [factor,dz,dbar]
  | succ n => simpa using factor_pow_succ_at β A.differentiableAt n

theorem differentiate_correct (β : ℂ) (s : Term) (z : ℂ) :
    factor β (term s) z = value (differentiate β s) z := by
  rcases s with ⟨c,i,j⟩
  unfold term
  change factor β (fun w => (c*(xpos w)^i)*(ypos w)^j) z = _
  have hx := xpos.differentiableAt (x:=z) (𝕜:=ℝ)
  have hy := ypos.differentiableAt (x:=z) (𝕜:=ℝ)
  rw [factor_mul_at β ((differentiableAt_const c).mul (hx.pow i)) (hy.pow j)]
  rw [factor_mul_at β (differentiableAt_const c) (hx.pow i),fpow,fpow]
  simp only [factor,dz,dbar,xpos.fderiv,ypos.fderiv,fderiv_const_apply,ContinuousLinearMap.zero_apply,
    zero_mul,mul_zero,sub_zero,zero_add,zero_div,add_zero,value,differentiate,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,term,Prod.fst,Prod.snd]
  simp [xpos,ypos]
  ring

def mixedTerms : List ℂ → List Term → List Term
  | [], s => s
  | β::bs, s => (mixedTerms bs s).flatMap (differentiate β)

private theorem value_append (a b : List Term) (z : ℂ) :
    value (a++b) z = value a z + value b z := by simp [value]

private theorem value_analytic (ts : List Term) (z : ℂ) : AnalyticAt ℝ (value ts) z := by
  induction ts with
  | nil => exact analyticAt_const
  | cons t ts ih => exact (((analyticAt_const.mul (xpos.analyticAt z |>.pow _)).mul
      (ypos.analyticAt z |>.pow _)).add ih)

private theorem differentiate_list (β : ℂ) (ts : List Term) :
    value (ts.flatMap (differentiate β)) = factor β (value ts) := by
  funext z
  induction ts with
  | nil => change (0:ℂ) = factor β (fun _ => 0) z; simp [factor,dz,dbar]
  | cons t ts ih =>
    rw [List.flatMap_cons,value_append,←differentiate_correct,ih]
    change _ = factor β (fun w => term t w+value ts w) z
    exact (factor_add (((analyticAt_const.mul (xpos.analyticAt z |>.pow _)).mul
      (ypos.analyticAt z |>.pow _)).differentiableAt) (value_analytic ts z).differentiableAt β).symm

theorem mixedTerms_correct (bs : List ℂ) (ts : List Term) :
    value (mixedTerms bs ts) = mixed bs (value ts) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [mixedTerms,differentiate_list,ih,mixed]

end MixedLoewner.CartesianPolynomial
