import MixedLoewner.KernelComplexMoments
import MixedLoewner.SlopeOperator

/-!
# Mixed differentiation of the integral transform

The coefficientwise differentiation step of Proposition 13.4.  The proof uses
finite sums only: derivatives of the moment polynomial, the factorial identity
for the mixed slope operator, and Taylor's polynomial formula reconstruct the
stable symbol inside the integral.
-/
noncomputable section
open Polynomial Finset MeasureTheory Complex
open scoped BigOperators
namespace MixedLoewner.KernelMoment
open SlopeOperator

theorem slope_weight_descFactorial (m d j : ℕ) (hj : j ≤ d) :
    weight (m+1) j * ((m+d).descFactorial (d-j) : ℂ) =
      (-1 : ℂ)^j * ((m+d).descFactorial d : ℂ) := by
  have hf := Nat.descFactorial_mul_descFactorial (n := m+d) (m := d)
    (k := d-j) (Nat.sub_le _ _)
  rw [show m+d-(d-j)=m+j by omega, Nat.sub_sub_self hj,
    Nat.add_descFactorial_eq_ascFactorial] at hf
  unfold weight
  rw [mul_assoc,← Nat.cast_mul,hf]

/-- Taylor's formula with the displacement written as `-(x-t)`. -/
theorem hasse_sum_reconstruct (A : ℂ[X]) (d : ℕ) (hA : A.natDegree ≤ d) (x t : ℂ) :
    (∑ j ∈ range (d+1), (-1 : ℂ)^j * (hasseDeriv j A).eval x * (x-t)^j) = A.eval t := by
  have hd : (taylor x A).natDegree < d+1 := by rw [natDegree_taylor]; omega
  have he := Polynomial.eval_eq_sum_range' hd (t-x)
  rw [taylor_eval,sub_add_cancel] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro j hj
  rw [taylor_coeff]
  have hs : t-x = -(x-t) := by ring
  rw [show (t-x)^j = (-1 : ℂ)^j*(x-t)^j by rw [hs,neg_pow]]
  ring

/-- The slope mixed operator passes through the convergent coefficient
integrals and evaluates its symbol at the integration variable. -/
theorem LA_transform_eval (w : ℝ → ℝ) (q : ℝ[X]) (m d : ℕ)
    (hi : MomentsIntegrable w q (m+d)) (A : ℂ[X]) (hA : A.natDegree ≤ d) (x : ℂ) :
    (LA d (m+1) A ((transform w q (m+d)).map ofRealHom)).eval x =
      ((m+d).descFactorial d : ℂ) *
        ∫ t : ℝ, A.eval (t:ℂ)*(x-(t:ℂ))^m*(q.eval t*w t : ℝ) := by
  let K : ℂ := (m+d).descFactorial d
  let F (j : ℕ) (t : ℝ) : ℂ :=
    (K * (-1:ℂ)^j * (hasseDeriv j A).eval x) *
      ((x-(t:ℂ))^(m+j)*(q.eval t*w t : ℝ))
  have hfi (j : ℕ) (hj : j ∈ range (d+1)) : Integrable (F j) :=
    (complex_transform_integrable w q (m+j)
      (hi.mono (by have := mem_range.mp hj; omega)) x).const_mul _
  have hrow (j : ℕ) (hj : j ∈ range (d+1)) :
      weight (m+1) j * (hasseDeriv j A).eval x *
        ((derivative^[d-j]) ((transform w q (m+d)).map ofRealHom)).eval x =
      ∫ t : ℝ, F j t := by
    have hj' : j ≤ d := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [complex_transform_iterated_derivative_eval w q (m+d) (d-j) (by omega) hi x,
      show m+d-(d-j)=m+j by omega]
    change _ = ∫ t : ℝ, (K * (-1:ℂ)^j * (hasseDeriv j A).eval x) *
      ((x-(t:ℂ))^(m+j)*(q.eval t*w t : ℝ))
    rw [integral_const_mul]
    have hf := slope_weight_descFactorial m d j hj'
    calc
      _ = (weight (m+1) j * ((m+d).descFactorial (d-j) : ℂ)) *
          (hasseDeriv j A).eval x *
          ∫ t : ℝ, (x-(t:ℂ))^(m+j)*(q.eval t*w t : ℝ) := by ring
      _ = _ := by rw [hf]; dsimp only [K]; ring
  have hsum (t : ℝ) : (∑ j ∈ range (d+1),F j t) =
      K*(A.eval (t:ℂ)*(x-(t:ℂ))^m*(q.eval t*w t : ℝ)) := by
    calc
      _ = K*((x-(t:ℂ))^m*(q.eval t*w t : ℝ))*
          ∑ j ∈ range (d+1), (-1:ℂ)^j*(hasseDeriv j A).eval x*(x-(t:ℂ))^j := by
        rw [mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        dsimp only [F]
        rw [pow_add]
        ring
      _ = _ := by rw [hasse_sum_reconstruct A d hA x (t:ℂ)]; ring
  simp only [LA,eval_finset_sum,eval_mul,eval_C]
  calc
    _ = ∑ j ∈ range (d+1),∫ t : ℝ,F j t := Finset.sum_congr rfl hrow
    _ = ∫ t : ℝ,∑ j ∈ range (d+1),F j t := (integral_finset_sum _ hfi).symm
    _ = ∫ t : ℝ,K*(A.eval (t:ℂ)*(x-(t:ℂ))^m*(q.eval t*w t : ℝ)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hsum
    _ = _ := integral_const_mul _ _

end MixedLoewner.KernelMoment
