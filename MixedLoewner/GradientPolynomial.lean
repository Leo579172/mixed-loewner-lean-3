import MixedLoewner.GradientSheets
import MixedLoewner.Perturbation

/-! Cartesian polynomial in the transverse variable whose real roots are
exactly the zeros of the angular derivative of the given potential. -/
noncomputable section
open Complex Polynomial Filter
open scoped Topology
namespace MixedLoewner.Analytic.Gradient

private abbrev Term := ℝ × ℕ × ℕ

private def angularPiece (c : ℝ) (i j : ℕ) (x : ℂ) : ℂ[X] :=
  monomial (j+1) (-(c:ℂ)*i*x^(i-1)) + monomial (j-1) ((c:ℂ)*j*x^(i+1))

def angularPolynomial (ts : List (ℝ × ℕ × ℕ)) (x : ℂ) : ℂ[X] :=
  (ts.map (fun b => angularPiece b.1 b.2.1 b.2.2 x)).sum

private theorem monomial_angular (c : ℝ) (i j : ℕ) (z : ℂ) :
    ((fderiv ℝ (fun w : ℂ => c*w.re^i*w.im^j) z (I*z) : ℝ):ℂ) =
      (angularPiece c i j (z.re:ℂ)).eval (z.im:ℂ) := by
  have hx := (hasDerivAt_pow i z.re).comp_hasFDerivAt z reCLM.hasFDerivAt
  have hy := (hasDerivAt_pow j z.im).comp_hasFDerivAt z imCLM.hasFDerivAt
  have hd := ((hx.const_mul c).mul hy).fderiv
  change (((fderiv ℝ (fun w => (c*((fun x : ℝ => x^i) ∘ Complex.re) w) *
       ((fun x : ℝ => x^j) ∘ Complex.im) w) z (I*z)):ℝ):ℂ) = _
  rw [hd]
  simp [angularPiece,ContinuousLinearMap.smul_apply,mul_re,mul_im,pow_succ]
  ring

theorem angularPolynomial_eval (ts : List (ℝ × ℕ × ℕ)) (z : ℂ) :
    (angularPolynomial ts (z.re:ℂ)).eval (z.im:ℂ) =
      ((fderiv ℝ (polynomialInput ts) z (I*z) : ℝ):ℂ) := by
  induction ts with
  | nil => rw [show polynomialInput []=fun _ => (0:ℝ) by funext x; simp [polynomialInput]]; simp [angularPolynomial]
  | cons b ts ih =>
    rcases b with ⟨c,i,j⟩
    have hf : DifferentiableAt ℝ (fun w : ℂ => c*w.re^i*w.im^j) z :=
      ((differentiableAt_const c).mul (reCLM.differentiableAt.pow i)).mul (imCLM.differentiableAt.pow j)
    have hd := fderiv_add hf (polynomialInput_analyticAt ts z).differentiableAt
    change (angularPiece c i j (z.re:ℂ)+angularPolynomial ts (z.re:ℂ)).eval (z.im:ℂ) = _
    rw [eval_add,ih,← monomial_angular]
    change _ = ((fderiv ℝ (fun w : ℂ => c*w.re^i*w.im^j+polynomialInput ts w) z (I*z):ℝ):ℂ)
    rw [hd]; simp

theorem angularPolynomial_analytic (ts : List (ℝ × ℕ × ℕ)) (j : ℕ) (x : ℂ) :
    AnalyticAt ℂ (fun x => (angularPolynomial ts x).coeff j) x := by
  induction ts with
  | nil => simpa [angularPolynomial] using (analyticAt_const (𝕜:=ℂ) (v:=(0:ℂ)) (x:=x))
  | cons b ts ih =>
    have piece : AnalyticAt ℂ (fun w => (angularPiece b.1 b.2.1 b.2.2 w).coeff j) x := by
      simp only [angularPiece,coeff_add,coeff_monomial]
      split_ifs <;> fun_prop
    simpa only [angularPolynomial,List.map_cons,List.sum_cons,coeff_add] using piece.fun_add ih

theorem angularPolynomial_bounded (ts : List (ℝ × ℕ × ℕ)) :
    ∃ N : ℕ, ∀ x : ℂ, (angularPolynomial ts x).natDegree≤N := by
  induction ts with
  | nil => exact ⟨0,fun x => by simp [angularPolynomial]⟩
  | cons b ts ih =>
    obtain ⟨N,hN⟩ := ih
    refine ⟨max (b.2.2+1) N,fun x => ?_⟩
    change (angularPiece b.1 b.2.1 b.2.2 x+angularPolynomial ts x).natDegree≤_
    refine (natDegree_add_le ..).trans (max_le_max ?_ (hN x))
    exact (natDegree_add_le ..).trans (max_le (natDegree_monomial_le _)
        ((natDegree_monomial_le _).trans (by omega)))

end MixedLoewner.Analytic.Gradient
