import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! # The sign of row reversal, from expansion of the reversal matrix -/
noncomputable section
open Matrix Finset
namespace MixedLoewner.TaylorToeplitz

private def revMatrix (n : ℕ) := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix Fin.revPerm id

private theorem rev_det (n : ℕ) : (revMatrix n).det = (-1:ℝ)^(n.choose 2) := by
  induction n with
  | zero => simp [Matrix.det_isEmpty]
  | succ n ih =>
    have hminor : (revMatrix (n+1)).submatrix Fin.succ (Fin.last n).succAbove = revMatrix n := by
      ext i j
      simp [revMatrix,Matrix.one_apply,Fin.rev_succ]
    rw [Matrix.det_succ_row_zero,Finset.sum_eq_single (Fin.last n)]
    · rw [hminor,ih]
      simp [revMatrix,Matrix.one_apply,Nat.choose_succ_succ,pow_add]
    · intro j _ hj
      simp [revMatrix,Matrix.one_apply,Ne.symm hj]
    · simp

theorem reversal_sign (n : ℕ) : (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤˣ) : ℤ) : ℝ)
    = (-1:ℝ)^(n*(n-1)/2) := by
  have h := Matrix.det_permute (Fin.revPerm : Equiv.Perm (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ)
  simpa only [revMatrix,Matrix.det_one,mul_one,Nat.choose_two_right] using h.symm.trans (rev_det n)

end MixedLoewner.TaylorToeplitz
