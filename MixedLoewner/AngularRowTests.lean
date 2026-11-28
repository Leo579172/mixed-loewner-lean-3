import MixedLoewner.AngularChainEvaluation
import MixedLoewner.SlopeOperatorMinors

/-! The finite normalized monomial tests recovering the coefficients of a
scalar differential operator at an individual angular coordinate. -/
noncomputable section
open Polynomial Filter Finset
open scoped Topology
namespace MixedLoewner.AngularSubresultant

/-- Kronecker delta test for arbitrary derivative order, including orders
above the test polynomial's degree. -/
theorem shiftedMonomial_derivatives (x : ℝ) (k h : ℕ) :
    iteratedDeriv h (fun u : ℝ => (u-x)^k / (k.factorial:ℝ)) x =
      if h=k then 1 else 0 := by
  let p : ℝ[X] := C (k.factorial:ℝ)⁻¹ * (X-C x)^k
  have he : (fun u : ℝ => (u-x)^k / (k.factorial:ℝ)) = p.eval := by
    funext u; simp [p,div_eq_inv_mul]
  have ht : taylor x p = C (k.factorial:ℝ)⁻¹ * X^k := by
    simp [p,taylor_apply,mul_comp,pow_comp,sub_comp]
  have hh := SlopeOperator.polynomial_jet p h x
  rw [← taylor_coeff,ht,coeff_C_mul,coeff_X_pow] at hh
  rw [he]
  dsimp only [TaylorToeplitz.jet] at hh
  split_ifs at hh ⊢ with e
  · subst h; field_simp at hh; exact hh
  · field_simp at hh; exact hh

theorem applyRow_shiftedMonomial (d : ℕ) (p : Row) (x : ℝ) (k : ℕ) (hk : k≤d) :
    applyRow d p (fun u : ℝ => (u-x)^k / (k.factorial:ℝ)) x = p (d-k) x := by
  rw [applyRow,Finset.sum_eq_single (d-k)]
  · rw [shiftedMonomial_derivatives,if_pos (by omega),mul_one]
  · intro i hi he
    rw [shiftedMonomial_derivatives,if_neg (by have := mem_range.mp hi; omega),mul_zero]
  · intro h; exact False.elim (h (mem_range.mpr (by omega)))

/-- Equality on finitely many test values identifies the whole coefficient
row at x when both operators have order at most d. -/
theorem row_eq_at_of_tests (d : ℕ) (p q : Row) (x : ℝ) (hp : Bounded p d) (hq : Bounded q d)
    (test : ∀ k≤d, applyRow d p (fun u : ℝ => (u-x)^k / (k.factorial:ℝ)) x =
      applyRow d q (fun u : ℝ => (u-x)^k / (k.factorial:ℝ)) x) :
    ∀ j, p j x = q j x := by
  intro j
  by_cases h : j≤d
  · have e := test (d-j) (by omega)
    simpa only [applyRow_shiftedMonomial _ _ _ _ (show d-j≤d by omega),show d-(d-j)=j by omega] using e
  · rw [hp j (by omega),hq j (by omega)]

end MixedLoewner.AngularSubresultant
