import MixedLoewner.TaylorToeplitz
import MixedLoewner.ReverseSign

/-! # Signed factorial weights in the real-pair minors of appendix A1 -/
noncomputable section
open Matrix Finset
open scoped BigOperators
namespace MixedLoewner.TaylorToeplitz

private def rowNumber {k : ℕ} : Fin k ⊕ Fin k → ℕ := Sum.elim Fin.val Fin.val
private def colNumber {k : ℕ} (j : Fin k ⊕ Fin k) : ℕ := (finSumFinEquiv j).val
private def rowFactor (n k : ℕ) (r : Fin k ⊕ Fin k) : ℝ :=
  (-1:ℝ)^rowNumber r / (n-k+rowNumber r).factorial
private def colFactor (n k : ℕ) (j : Fin k ⊕ Fin k) : ℝ :=
  (-1:ℝ)^colNumber j * (n-k+colNumber j).factorial

/-- The term with degree displacement `j-r` has its ordinary Leibniz
sign and its rising factorial, written as a quotient of two factorials. -/
def scaled (n k : ℕ) (Y X : ℕ → ℝ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  fun r j => if rowNumber r ≤ colNumber j then
    (-1:ℝ)^(colNumber j-rowNumber r) * (n-k+colNumber j).factorial /
      (n-k+rowNumber r).factorial * shifted k Y X r j else 0

private theorem sign_shift {i j : ℕ} (h : i ≤ j) : (-1:ℝ)^i * (-1)^j = (-1)^(j-i) := by
  have he : (-1:ℝ)^i * (-1)^i = 1 := by rw [← mul_pow]; simp
  calc
    _ = (-1:ℝ)^i * ((-1)^i * (-1)^(j-i)) := by
      congr 1; rw [← pow_add,Nat.add_sub_of_le h]
    _ = _ := by rw [← mul_assoc,he,one_mul]

private theorem scaled_as_diagonals (n k : ℕ) (Y X : ℕ → ℝ) :
    scaled n k Y X = diagonal (rowFactor n k) * shifted k Y X * diagonal (colFactor n k) := by
  ext r j
  rw [mul_diagonal,diagonal_mul]
  by_cases h : rowNumber r ≤ colNumber j
  · simp only [scaled,if_pos h,rowFactor,colFactor]
    rw [← sign_shift h]; ring
  · have hz : shifted k Y X r j = 0 := by cases r <;> exact if_neg h
    simp [scaled,h,hz]

/-- Positive factorial product left by the diagonal operations. When `k ≤ n`,
this is the product of `(n+i)!/(n-k+i)!` over `i=0,…,k-1`. -/
def factorialWeight (n k : ℕ) : ℝ :=
  ∏ i : Fin k, ((n-k+(k+i.val)).factorial : ℝ)/(n-k+i.val).factorial

theorem factorialWeight_pos (n k : ℕ) : 0 < factorialWeight n k := by
  apply Finset.prod_pos; intro i _; positivity

private theorem scale_product (n k : ℕ) : (∏ i, rowFactor n k i) * (∏ j, colFactor n k j) =
    (-1:ℝ)^k * factorialWeight n k := by
  rw [← Finset.prod_mul_distrib,Fintype.prod_sum_type]
  have left (i : Fin k) : rowFactor n k (.inl i) * colFactor n k (.inl i) = 1 := by
    change ((-1:ℝ)^i.val/(n-k+i.val).factorial) * ((-1)^i.val*(n-k+i.val).factorial) = 1
    have h := sign_shift (le_refl i.val)
    simp only [Nat.sub_self,pow_zero] at h
    field_simp; nlinarith
  have right (i : Fin k) : rowFactor n k (.inr i) * colFactor n k (.inr i) =
      (-1:ℝ)^k * (((n-k+(k+i.val)).factorial : ℝ)/(n-k+i.val).factorial) := by
    change (-1:ℝ)^i.val / (n-k+i.val).factorial * ((-1)^(k+i.val)*(n-k+(k+i.val)).factorial) = _
    have h := sign_shift (Nat.le_add_left i.val k)
    rw [Nat.add_sub_cancel_right] at h
    rw [← h]; ring
  simp_rw [left,right]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const_one,one_mul,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← pow_mul,factorialWeight]
  congr 1
  rw [neg_one_pow_eq_pow_mod_two (k*k),neg_one_pow_eq_pow_mod_two k]
  congr 1; rw [Nat.mul_mod]; rcases Nat.mod_two_eq_zero_or_one k with h|h <;> simp [h]

/-- Determinant of the signed factorial-weighted `(L_Y,L_X)` rows. -/
theorem scaled_det (n k : ℕ) (Y X h : ℕ → ℝ) (hc : X = HomogeneousBoundary.convolution Y h) :
    (scaled n k Y X).det = (-1:ℝ)^k * factorialWeight n k *
      (-1)^(k*(k-1)/2) * Y 0 ^ (k+k) * (hankel k h).det := by
  rw [scaled_as_diagonals, Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal,
    shifted_det k Y X h hc,reversal_sign,← scale_product]
  ring

open Characteristic
/-- No determinant nonvanishing assumption is required for the real-pair minors of
an actual stable symbol. -/
theorem scaled_symbol_nonzero {d : ℕ} {α : Fin d → ℂ} (data : CharacteristicData α)
    (n k : ℕ) (hk : k ≤ d) (t : ℝ) (ht : ∀ i, t ≠ data.c i) :
    (scaled n k (jet (symbolParts (List.ofFn α)).1.eval t)
      (jet (fun x => -((symbolParts (List.ofFn α)).2.eval x)) t)).det ≠ 0 := by
  rw [scaled_as_diagonals,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
  have hprod : (∏ i, rowFactor n k i) * (∏ j, colFactor n k j) ≠ 0 := by
    rw [scale_product]; exact mul_ne_zero (by norm_num) (factorialWeight_pos n k).ne'
  exact mul_ne_zero (mul_ne_zero ((mul_ne_zero_iff.mp hprod).1) (shifted_symbol_nonzero data k hk t ht))
    ((mul_ne_zero_iff.mp hprod).2)

end MixedLoewner.TaylorToeplitz
