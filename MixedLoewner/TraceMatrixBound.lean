import MixedLoewner.TraceNorm

/-! # Uniform matrix bounds for ramified trace coefficients

The sum of all absolute matrix entries bounds every weighted row.
Applying this twice, to the off-diagonal trace and to the inverse
characteristic matrix, yields a bound independent of the coefficient index.
-/

open MixedLoewner.Moments
open scoped BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

def matrixMass {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : ℝ := ∑ i, ∑ j, |M i j|

theorem matrixMass_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ matrixMass M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem weighted_row {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ)
    {w B : ℝ} (hw : 0 ≤ w) (hB : 0 ≤ B) (hb : ∀ i, |z i| * w ≤ B) (i : Fin d) :
    |M.mulVec z i| * w ≤ matrixMass M * B := by
  have row : (∑ j, |M i j|) ≤ matrixMass M :=
    Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun j _ => abs_nonneg (M k j)))
      (Finset.mem_univ i)
  calc
    |M.mulVec z i| * w ≤ (∑ j, |M i j * z j|) * w :=
      mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs (fun j => M i j * z j) Finset.univ) hw
    _ = ∑ j, |M i j| * (|z j| * w) := by simp only [Finset.sum_mul, abs_mul, mul_assoc]
    _ ≤ ∑ j, |M i j| * B := Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _))
    _ ≤ matrixMass M * B := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right row hB

theorem mass_row_bound {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ)
    (n : ℕ) {t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hb : ∀ i, |z i| * t^n ≤ B) (i : Fin d) :
    |M.mulVec z i| * t^n ≤ matrixMass M * B :=
  weighted_row M z (pow_nonneg ht n) hB hb i

theorem mass_inverse_bound {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hm : IsUnit M)
    (z : Fin d → ℝ) (n : ℕ) {t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hb : ∀ i, |M.mulVec z i| * t^n ≤ B) (i : Fin d) :
    |z i| * t^n ≤ matrixMass M⁻¹ * B := by
  have h := mass_row_bound M⁻¹ (M.mulVec z) n ht hB hb i
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hm),
    Matrix.one_mulVec] at h

theorem mass_trace_bound {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (order : Fin d → ℕ)
    (e : ℕ) (E : ℝ) (h : Fin d → ℕ → ℝ) (u : ℕ → Fin d → ℝ)
    {t δ C : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (h₀ : ∀ i, h i 0 = 1) (tail : ∀ i, TailBound (h i) t δ)
    (S n : ℕ) (horder : ∀ i, order i ≤ S) (hsE : ∀ i, (order i : ℝ) ≤ E)
    (hu : ∀ j ≤ n, ∀ i, |u j i| * t^j ≤ C) (hn : ∀ i, u n i = 0) (row : Fin d) :
    |trace M order e E h u n row| * t^n / fallingFactor (E+(n : ℝ)/e) (order row)
      ≤ matrixMass M * C * ((1+δ)^S-1) := by
  let F := fallingFactor (E+(n : ℝ)/e) (order row)
  have hF : 0 < F := fallingFactor_pos <| (hsE row).trans <|
    le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg e))
  let z (i : Fin d) := iterated e E (h i) (fun j => u j i) (order row) n
  have hbase : 1 ≤ 1+δ := by linarith
  have hmag : 0 ≤ C*((1+δ)^S-1) := mul_nonneg hC (sub_nonneg.mpr (one_le_pow₀ hbase))
  have hcoef (i : Fin d) : |z i| * (t^n/F) ≤ C*((1+δ)^S-1) := by
    have hb := normalized_previous_bound e E (h i) (fun j => u j i) ht hδ hC
      (h₀ i) (tail i) (order row) (hsE row) n (fun j hj => hu j hj i) (hn i)
    rw [mul_div_assoc] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (pow_le_pow_right₀ hbase (horder row)) _) hC)
  have hb := weighted_row M z (div_nonneg (pow_nonneg ht n) hF.le) hmag hcoef row
  change |M.mulVec z row| * t^n / F ≤ _
  simpa only [mul_div_assoc, mul_assoc] using hb

end
end MixedLoewner.RamifiedTrace
