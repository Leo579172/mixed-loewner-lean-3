import MixedLoewner.WronskianGeometry

/-!
# The monic operator defined by a nonsingular Wronskian

The reduced operator in the relative Rolle induction is constructed from its
kernel functions. Its coefficients are explicit cofactors divided by their
Wronskian. In particular, monicity, regularity and kernel annihilation are
proved properties of an actual coefficient row.
-/

noncomputable section
open Matrix Finset
open scoped BigOperators

namespace MixedLoewner.Analytic
open AngularSubresultant

def wronskianMinor {n : ℕ} (f : Fin n → ℝ → ℝ) (i : Fin (n+1)) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun r j => iteratedDeriv (i.succAbove r).val (f j) t

def wronskianCoefficient {n : ℕ} (f : Fin n → ℝ → ℝ) (i : Fin (n+1)) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ (i.val+n) * (wronskianMinor f i t).det / scalarWronskian f t

/-- Coefficients are indexed in descending differential order. -/
def wronskianRow {n : ℕ} (f : Fin n → ℝ → ℝ) : Row :=
  fun j t => if h : j ≤ n then wronskianCoefficient f ⟨n-j, by omega⟩ t else 0

theorem wronskianRow_bounded {n : ℕ} (f : Fin n → ℝ → ℝ) : Bounded (wronskianRow f) n := by
  intro j hj
  funext t
  simp [wronskianRow, not_le.mpr hj]

theorem wronskianCoefficient_last {n : ℕ} (f : Fin n → ℝ → ℝ) (t : ℝ)
    (hn : scalarWronskian f t ≠ 0) : wronskianCoefficient f (Fin.last n) t = 1 := by
  have he : wronskianMinor f (Fin.last n) t = scalarJetMatrix f t := by
    ext i j
    simp [wronskianMinor, scalarJetMatrix]
  simp only [wronskianCoefficient, Fin.val_last, he]
  rw [show n+n = 2*n by omega, pow_mul]
  norm_num
  change scalarWronskian f t / scalarWronskian f t = 1
  exact div_self hn

theorem wronskianRow_monic {n : ℕ} (f : Fin n → ℝ → ℝ) (t : ℝ)
    (hn : scalarWronskian f t ≠ 0) : wronskianRow f 0 t = 1 := by
  simpa [wronskianRow] using wronskianCoefficient_last f t hn

theorem wronskianRow_regular {n : ℕ} (f : Fin n → ℝ → ℝ) {t : ℝ}
    (hf : ∀ j, AnalyticAt ℝ (f j) t) (hn : scalarWronskian f t ≠ 0) :
    RegularAt (wronskianRow f) t := by
  have hm (i : Fin (n+1)) : AnalyticAt ℝ (fun x => (wronskianMinor f i x).det) t := by
    simp only [wronskianMinor, Matrix.det_apply']
    apply Finset.analyticAt_sum
    intro σ _
    apply analyticAt_const.mul
    apply Finset.analyticAt_prod
    intro j _
    rw [iteratedDeriv_eq_iterate]
    exact (hf j).iterated_deriv _
  intro j
  by_cases hj : j ≤ n
  · change AnalyticAt ℝ (fun x => if h : j ≤ n then wronskianCoefficient f ⟨n-j, by omega⟩ x else 0) t
    simp only [dif_pos hj, wronskianCoefficient]
    exact (analyticAt_const.mul (hm _)).div (scalarWronskian_analytic f hf) hn
  · change AnalyticAt ℝ (fun x => if h : j ≤ n then wronskianCoefficient f ⟨n-j, by omega⟩ x else 0) t
    simp only [dif_neg hj]
    exact analyticAt_const

/-- The Wronskian quotient is exactly the application of the constructed
coefficient row, on arbitrary scalar inputs. -/
theorem wronskianRow_apply {n : ℕ} (f : Fin n → ℝ → ℝ) (v : ℝ → ℝ) (t : ℝ) :
    applyRow n (wronskianRow f) v t =
      scalarWronskian (Fin.snoc f v) t / scalarWronskian f t := by
  have hminor (i : Fin (n+1)) :
      (scalarJetMatrix (Fin.snoc f v) t).submatrix i.succAbove (Fin.last n).succAbove =
        wronskianMinor f i t := by
    ext r j
    simp [scalarJetMatrix, wronskianMinor]
  have hexp := Matrix.det_succ_column (scalarJetMatrix (Fin.snoc f v) t) (Fin.last n)
  simp only [hminor, scalarJetMatrix, Fin.snoc_last, Fin.val_last] at hexp
  change _ = (scalarJetMatrix (Fin.snoc f v) t).det / scalarWronskian f t
  rw [hexp, Finset.sum_div]
  have hrev := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (n+1)))
    (fun i : Fin (n+1) => wronskianCoefficient f i t * iteratedDeriv i.val v t)
  have hsum : (∑ i : Fin (n+1), wronskianCoefficient f i t * iteratedDeriv i.val v t) =
      ∑ i : Fin (n+1),
        (-1 : ℝ) ^ (i.val+n) * iteratedDeriv i.val v t * (wronskianMinor f i t).det /
          scalarWronskian f t := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp [wronskianCoefficient]
    ring
  rw [← hsum, ← hrev]
  rw [applyRow, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp only [wronskianRow, dif_pos (by omega : i.val ≤ n), Fin.revPerm_apply, Fin.val_rev]
  congr 2 <;> simp [Fin.ext_iff, Fin.val_rev]

/-- Every defining function is annihilated, because the augmented Wronskian
has a repeated column. -/
theorem wronskianRow_annihilates {n : ℕ} (f : Fin n → ℝ → ℝ) (j : Fin n) :
    applyRow n (wronskianRow f) (f j) = 0 := by
  funext t
  rw [wronskianRow_apply]
  have hz : scalarWronskian (Fin.snoc f (f j)) t = 0 := by
    apply Matrix.det_zero_of_column_eq (show j.castSucc ≠ Fin.last n by
      intro he
      have hval := congrArg Fin.val he
      have := j.isLt
      change j.val = n at hval
      omega)
    intro i
    simp [scalarJetMatrix]
  rw [hz, zero_div]
  rfl

end MixedLoewner.Analytic
