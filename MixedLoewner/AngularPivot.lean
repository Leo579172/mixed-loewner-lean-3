import MixedLoewner.AngularSubresultantBase
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Two pivots for the principal differential subresultant. -/
noncomputable section
open Matrix Equiv
namespace MixedLoewner.AngularSubresultant

/-- The first k rows come from A and the remaining k from B. -/
def collate (k : ℕ) (A B : ℕ → ℕ → ℝ) : Matrix (Fin (k+k)) (Fin (k+k)) ℝ :=
  fun i j => if i.val < k then A i.val j.val else B (i.val-k) j.val

theorem collate_det (k : ℕ) (A B : ℕ → ℕ → ℝ) :
    (collate k A B).det =
      (fromRows (fun (i : Fin k) (j : Fin k ⊕ Fin k) => A i.val (finSumFinEquiv j).val)
        (fun (i : Fin k) (j : Fin k ⊕ Fin k) => B i.val (finSumFinEquiv j).val)).det := by
  rw [← det_submatrix_equiv_self finSumFinEquiv (collate k A B)]
  congr 1
  ext i j
  cases i <;> simp [collate,fromRows]

private theorem strip {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (h : ∀ i, A i 0 = if i=0 then 1 else 0) :
    A.det = (A.submatrix Fin.succ Fin.succ).det := by
  rw [det_succ_column_zero,Finset.sum_eq_single (0 : Fin (n+1))]
  · simp [h]
  · intro b _ hb
    simp [h,hb]
  · simp

private theorem rotate_pow (n k : ℕ) (i : Fin (n+1)) :
    ((finRotate (n+1)) ^ k) i = i+k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih,finRotate_succ_apply,Nat.cast_succ,add_assoc]

/-- Removing a copy of the preceding second-block row from noninitial first-block
rows preserves the determinant. -/
private theorem subtractRows (k : ℕ) (A B S : ℕ → ℕ → ℝ)
    (h : ∀ i < k, ∀ j, A (i+1) j = S i j + B i j) :
    (collate (k+1) A B).det =
      (collate (k+1) (fun i => if i=0 then A 0 else S (i-1)) B).det := by
  rw [collate_det,collate_det]
  let lower : Matrix (Fin (k+1)) (Fin (k+1) ⊕ Fin (k+1)) ℝ :=
    fun i j => B i.val (finSumFinEquiv j).val
  let upper : Matrix (Fin (k+1)) (Fin (k+1) ⊕ Fin (k+1)) ℝ :=
    fun i j => (if i.val=0 then A 0 else S (i.val-1)) (finSumFinEquiv j).val
  let C : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
    fun i j => if j.val+1=i.val then 1 else 0
  have mult : (fun (i : Fin (k+1)) (j : Fin (k+1) ⊕ Fin (k+1)) =>
      A i.val (finSumFinEquiv j).val) = upper + C * lower := by
    ext i j
    induction i using Fin.cases with
    | zero => simp [upper,lower,C,Matrix.mul_apply]
    | succ i =>
      have hfun (v : Fin (k+1)) : v.val+1=i.succ.val ↔ v=i.castSucc := by
        simp [Fin.ext_iff]
      simp [upper,lower,C,Matrix.mul_apply,hfun,ite_mul,Finset.sum_ite_eq',h i.val i.isLt]
      have H (v : Fin (k+1)) : v.val=i.val ↔ v=i.castSucc := ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩
      simp [H]
  change (fromRows _ lower).det = (fromRows upper lower).det
  rw [mult]
  have he : fromBlocks 1 C 0 1 * fromRows upper lower = fromRows (upper+C*lower) lower := by
    rw [fromBlocks_mul_fromRows]
    simp
  rw [← he,det_mul,det_fromBlocks_zero₂₁,det_one,one_mul,one_mul]

private theorem rotate_val (k : ℕ) (i : Fin (k+k+1)) :
    (((finRotate (k+k+1)) ^ k) i).val =
      if i.val ≤ k then i.val+k else i.val-(k+1) := by
  rw [rotate_pow,Fin.val_add,Fin.val_natCast,Nat.mod_eq_of_lt (show k < k+k+1 by omega)]
  split_ifs with hi
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    omega

/-- An even cyclic permutation moves the k corrected rows past the k+1
second-block rows. The two remaining leading columns each have a unit pivot. -/
theorem pivot (k : ℕ) (A B S : ℕ → ℕ → ℝ)
    (hadd : ∀ i < k, ∀ j, A (i+1) j = S i j + B i j)
    (ha : A 0 0 = 1) (hb : ∀ i ≤ k, B i 0 = 0) (hb1 : B 0 1 = 1)
    (hb2 : ∀ i < k, B (i+1) 1 = 0)
    (hs0 : ∀ i < k, S i 0 = 0) (hs1 : ∀ i < k, S i 1 = 0) :
    (collate (k+1) A B).det =
      (collate k (fun i j => B (i+1) (j+2)) (fun i j => S i (j+2))).det := by
  rw [subtractRows k A B S hadd]
  let P (i : ℕ) := if i=0 then A 0 else S (i-1)
  let N : Matrix (Fin (k+k+1+1)) (Fin (k+k+1+1)) ℝ :=
    fun i j => if i.val < k+1 then P i.val j.val else B (i.val-(k+1)) j.val
  have hN : (collate (k+1) P B).det = N.det := by
    exact (det_submatrix_equiv_self (finCongr (by omega)) (collate (k+1) P B)).symm
  change (collate (k+1) P B).det = _
  rw [hN,strip]
  · let H := N.submatrix Fin.succ Fin.succ
    let σ := (finRotate (k+k+1))^k
    have hsign : Equiv.Perm.sign σ = 1 := by
      simp [σ,sign_finRotate,pow_add,← mul_pow]
    let D := H.submatrix σ id
    have hD : D.det = H.det := by
      rw [show D = H.submatrix σ id from rfl,det_permute,hsign]; simp
    change H.det = _
    rw [← hD]
    have hentry (i j : Fin (k+k+1)) :
        D i j = if i.val ≤ k then B i.val (j.val+1) else S (i.val-(k+1)) (j.val+1) := by
      change (if (σ i).val+1 < k+1 then P ((σ i).val+1) (j.val+1)
        else B ((σ i).val+1-(k+1)) (j.val+1)) = _
      rw [show (σ i).val = _ from rotate_val k i]
      by_cases hi : i.val ≤ k
      · rw [if_pos hi,if_neg (by omega),if_pos hi]
        congr 1; omega
      · rw [if_neg hi,if_pos (by have := i.isLt; omega),if_neg hi]
        simp [P]
    rw [strip D]
    · congr 1
      ext i j
      change D i.succ j.succ = _
      rw [hentry]
      simp only [Fin.val_succ,collate]
      by_cases hi : i.val < k
      · rw [if_pos (by omega),if_pos hi]
      · rw [if_neg (by omega),if_neg hi]
        congr 1; omega
    · intro i
      rw [hentry]
      by_cases hi : i=0
      · subst i; simp [hb1]
      · rw [if_neg hi]
        by_cases hk : i.val ≤ k
        · rw [if_pos hk]
          have hpos : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
          convert hb2 (i.val-1) (by omega) using 2; omega
        · rw [if_neg hk]
          exact hs1 _ (by have := i.isLt; omega)
  · intro i
    change (if i.val < k+1 then P i.val 0 else B (i.val-(k+1)) 0) = _
    by_cases hi : i=0
    · subst i; simp [P,ha]
    · rw [if_neg hi]
      by_cases hk : i.val < k+1
      · rw [if_pos hk,show P i.val = S (i.val-1) by
          exact if_neg (fun h => hi (Fin.ext h))]
        exact hs0 _ (by have := (show i.val ≠ 0 from fun h => hi (Fin.ext h)); omega)
      · rw [if_neg hk]; exact hb _ (by have := i.isLt; omega)

end MixedLoewner.AngularSubresultant
