import MixedLoewner.KernelMomentTransform

/-! # Linearity of the convergent polynomial integral representation -/
noncomputable section
open Polynomial MeasureTheory
namespace MixedLoewner.KernelMoment

theorem moment_add (w : ℝ → ℝ) (p q : ℝ[X]) {n j : ℕ} (hj : j ≤ n)
    (hp : MomentsIntegrable w p n) (hq : MomentsIntegrable w q n) :
    moment w (p+q) j = moment w p j+moment w q j := by
  simp only [moment,eval_add,mul_add,add_mul]
  exact integral_add (hp j hj) (hq j hj)

theorem transform_add (w : ℝ → ℝ) (p q : ℝ[X]) (n : ℕ)
    (hp : MomentsIntegrable w p n) (hq : MomentsIntegrable w q n) :
    transform w (p+q) n = transform w p n+transform w q n := by
  ext k
  rw [Polynomial.coeff_add]
  by_cases hk : k ≤ n
  · rw [transform_coeff w (p+q) hk,transform_coeff w p hk,transform_coeff w q hk,
      moment_add w p q (Nat.sub_le _ _) hp hq]
    ring
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      ((transform_natDegree_le w (p+q) n).trans_lt (Nat.lt_of_not_ge hk)),
      Polynomial.coeff_eq_zero_of_natDegree_lt
      ((transform_natDegree_le w p n).trans_lt (Nat.lt_of_not_ge hk)),
      Polynomial.coeff_eq_zero_of_natDegree_lt
      ((transform_natDegree_le w q n).trans_lt (Nat.lt_of_not_ge hk)),add_zero]

theorem transform_smul (w : ℝ → ℝ) (q : ℝ[X]) (a : ℝ) (n : ℕ) :
    transform w (a • q) n = a • transform w q n := by
  simpa only [Polynomial.smul_eq_C_mul] using transform_C_mul w q a n

end MixedLoewner.KernelMoment
