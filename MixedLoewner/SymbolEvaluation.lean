import MixedLoewner.Shear
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Evaluation of a univariate differential symbol at a fixed homogeneous order.
The coefficient of degree j multiplies j imaginary and d−j real derivatives. -/

noncomputable section
open Complex Polynomial
open scoped BigOperators Polynomial
namespace MixedLoewner.Characteristic

def evaluateSymbol (d : ℕ) (A : ℝ[X]) (F : ℂ → ℝ) (z : ℂ) : ℝ :=
  ∑ j ∈ Finset.range (d+1), A.coeff j *
    directions (List.replicate j I ++ List.replicate (d-j) 1) F z

theorem evaluate_add (d : ℕ) (A B : ℝ[X]) (F : ℂ → ℝ) (z : ℂ) :
    evaluateSymbol d (A+B) F z = evaluateSymbol d A F z + evaluateSymbol d B F z := by
  simp [evaluateSymbol,add_mul,Finset.sum_add_distrib]

theorem evaluate_sub (d : ℕ) (A B : ℝ[X]) (F : ℂ → ℝ) (z : ℂ) :
    evaluateSymbol d (A-B) F z = evaluateSymbol d A F z - evaluateSymbol d B F z := by
  simp [evaluateSymbol,sub_mul,Finset.sum_sub_distrib]

theorem evaluate_C_mul (d : ℕ) (c : ℝ) (A : ℝ[X]) (F : ℂ → ℝ) (z : ℂ) :
    evaluateSymbol d (C c*A) F z = c * evaluateSymbol d A F z := by
  simp [evaluateSymbol,Polynomial.coeff_C_mul, mul_assoc,Finset.mul_sum]

theorem evaluate_finset_sum {ι : Type*} (d : ℕ) (s : Finset ι) (a : ι → ℝ[X])
    (F : ℂ → ℝ) (z : ℂ) :
    evaluateSymbol d (∑ i ∈ s, a i) F z = ∑ i ∈ s, evaluateSymbol d (a i) F z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evaluateSymbol]
  | insert i s hi ih => simp [hi,evaluate_add,ih]

private theorem derivative_evaluate (d : ℕ) (A : ℝ[X]) {F : ℂ → ℝ} {z : ℂ}
    (hf : AnalyticAt ℝ F z) (v : ℂ) :
    fderiv ℝ (evaluateSymbol d A F) z v =
      ∑ j ∈ Finset.range (d+1), A.coeff j *
        directions (v :: (List.replicate j I ++ List.replicate (d-j) 1)) F z := by
  let vs (j : ℕ) := List.replicate j I ++ List.replicate (d-j) 1
  have h (j : ℕ) : HasFDerivAt (fun w => A.coeff j * directions (vs j) F w)
      (A.coeff j • fderiv ℝ (directions (vs j) F) z) z :=
    (directions_analyticAt hf (vs j)).differentiableAt.hasFDerivAt.const_smul (A.coeff j)
  have hd := (HasFDerivAt.sum (u := Finset.range (d+1)) (fun j _ => h j)).fderiv
  unfold evaluateSymbol
  rw [hd,ContinuousLinearMap.sum_apply]
  rfl

theorem evaluate_X (d : ℕ) (A : ℝ[X]) {F : ℂ → ℝ} {z : ℂ} (hf : AnalyticAt ℝ F z) :
    evaluateSymbol (d+1) (X*A) F z = fderiv ℝ (evaluateSymbol d A F) z I := by
  rw [derivative_evaluate d A hf, evaluateSymbol, Finset.sum_range_succ']
  simp only [Polynomial.coeff_X_mul_zero, zero_mul,add_zero,Polynomial.coeff_X_mul,
    Nat.add_sub_add_right,List.replicate_succ,List.cons_append]

theorem evaluate_raise (d : ℕ) (A : ℝ[X]) {F : ℂ → ℝ} {z : ℂ}
    (hf : AnalyticAt ℝ F z) (hA : A.degree ≤ d) :
    evaluateSymbol (d+1) A F z = fderiv ℝ (evaluateSymbol d A F) z 1 := by
  rw [derivative_evaluate d A hf, evaluateSymbol, Finset.sum_range_succ]
  have hz : A.coeff (d+1) = 0 := Polynomial.coeff_eq_zero_of_degree_lt
    (hA.trans_lt (by exact_mod_cast Nat.lt_succ_self d))
  rw [hz,zero_mul,add_zero]
  refine Finset.sum_congr rfl (fun j hj => congrArg (A.coeff j * ·) ?_)
  have hle := Finset.mem_range.mp hj
  rw [show d+1-j = (d-j)+1 by omega,List.replicate_succ]
  exact (directions_perm hf List.perm_middle).self_of_nhds

end MixedLoewner.Characteristic
