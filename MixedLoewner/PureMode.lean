import MixedLoewner.Interpolation
import MixedLoewner.OrthogonalPolynomials
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The pure-mode coefficient at the indicial system (M2)

A pure mode with input row `L=d-1-r` has one nonzero prescribed datum.
This file solves its real finite-dimensional leading-coefficient system
explicitly, proves uniqueness, and calculates the next output derivative.
The application to analytic trace inversion also needs to identify the
leading data with these equations. That analytic step is outside this file.
-/

namespace MixedLoewner.PureMode
open Polynomial MixedLoewner.Interpolation MixedLoewner.Moments
open scoped BigOperators

noncomputable section

def inputRow {d : ℕ} (v u : Fin d → ℝ) (l : ℕ) : ℝ :=
  ∑ i, u i * v i^l * barycentric v i

def outputRow {d : ℕ} (v weights u : Fin d → ℝ) (a : ℕ) : ℝ :=
  ∑ i, weights i * u i * v i^a

def PureData {d : ℕ} (v weights u : Fin d → ℝ) (L r : ℕ) (E datum : ℝ) : Prop :=
  (∀ l, l ≤ L → fallingFactor E l * inputRow v u l = (if l = L then datum else 0)) ∧
  (∀ a, a < r → fallingFactor E (d+a) * outputRow v weights u a = 0)

theorem fallingFactor_add (E : ℝ) (L n : ℕ) :
    fallingFactor E (L+n) = fallingFactor E L * fallingFactor (E-L) n := by
  unfold fallingFactor
  rw [Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [Nat.cast_add]
  ring

theorem inputRow_scale {d : ℕ} (v u : Fin d → ℝ) (l : ℕ) (c : ℝ) :
    inputRow v (fun i => c * u i) l = c * inputRow v u l := by
  unfold inputRow
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem outputRow_scale {d : ℕ} (v weights u : Fin d → ℝ) (a : ℕ) (c : ℝ) :
    outputRow v weights (fun i => c * u i) a = c * outputRow v weights u a := by
  unfold outputRow
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem monic_inputRows {d L r l : ℕ} (shape : L+r+1=d) (hl : l ≤ L)
    (v : Fin d → ℝ) (hv : Function.Injective v) (p : ℝ[X]) (hm : p.Monic)
    (hd : p.natDegree = r) :
    inputRow v (fun i => p.eval (v i)) l = if l = L then 1 else 0 := by
  have hp : p * X^l ≠ 0 := mul_ne_zero hm.ne_zero (pow_ne_zero _ X_ne_zero)
  have H : (p*X^l).natDegree = r+l := by rw [natDegree_mul_X_pow _ hm.ne_zero, hd]
  have hh : (p*X^l).degree < (d : WithBot ℕ) :=
    (natDegree_lt_iff_degree_lt hp).mp (by omega)
  have ht := topCoefficient v hv (p*X^l) hh
  simp only [eval_mul, eval_pow, eval_X] at ht
  unfold inputRow
  rw [← ht]
  split <;> rename_i h
  · rw [show d-1 = p.natDegree+l by omega, coeff_mul_X_pow, hm.coeff_natDegree]
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem eval_outputRow {d : ℕ} (v weights : Fin d → ℝ) (p : ℝ[X]) (a : ℕ) :
    outputRow v weights (fun i => p.eval (v i)) a = weightedPair v weights p (X^a) := by
  simp [outputRow, weightedPair, mul_assoc]

def solutionVector {d : ℕ} (v : Fin d → ℝ) (p : ℝ[X]) (E datum : ℝ) (L : ℕ) :
    Fin d → ℝ := fun i => (datum / fallingFactor E L) * p.eval (v i)

theorem solutionVector_pureData {d L r : ℕ} (shape : L+r+1=d)
    (v weights : Fin d → ℝ) (hv : Function.Injective v) (p : ℝ[X]) (hm : p.Monic)
    (hd : p.natDegree = r) (orth : OrthogonalBelow v weights p)
    (E datum : ℝ) (hn : (L : ℝ) ≤ E) :
    PureData v weights (solutionVector v p E datum L) L r E datum := by
  constructor
  · intro l hl
    unfold solutionVector
    rw [inputRow_scale v (fun i => p.eval (v i)), monic_inputRows shape hl v hv p hm hd]
    split <;> rename_i he
    · subst l
      have hnz := (fallingFactor_pos hn).ne'
      field_simp
    · simp
  · intro a ha
    unfold solutionVector
    rw [outputRow_scale v weights (fun i => p.eval (v i)), eval_outputRow]
    have hless : (X^a : ℝ[X]).degree < p.degree := by
      rw [degree_X_pow, degree_eq_natDegree hm.ne_zero, hd]
      exact WithBot.coe_lt_coe.mpr ha
    rw [orth _ hless, mul_zero, mul_zero]

theorem pureData_unique {d L r : ℕ} (shape : L+r+1=d)
    (v weights : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < weights i)
    (E datum : ℝ) (hE : ((2*d-1 : ℕ) : ℝ) ≤ E)
    {u u' : Fin d → ℝ} (H : PureData v weights u L r E datum)
    (H' : PureData v weights u' L r E datum) : u = u' := by
  have hkernel : ∀ i, (u i-u' i) = 0 := by
    apply mixedRowsKernel (r := r) v weights (fun i => u i-u' i) hv hw
    · intro l hl
      have hl' : l ≤ L := by omega
      have hn : 0 < fallingFactor E l := fallingFactor_pos (le_trans (Nat.cast_le.mpr (by omega)) hE)
      have hr := (H.1 l hl').trans (H'.1 l hl').symm
      have hz : inputRow v u l = inputRow v u' l := mul_left_cancel₀ hn.ne' hr
      simpa [inputRow, sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr hz
    · intro a ha
      have hn : 0 < fallingFactor E (d+a) := fallingFactor_pos (le_trans (Nat.cast_le.mpr (by omega)) hE)
      have hr := (H.2 a ha).trans (H'.2 a ha).symm
      have hz : outputRow v weights u a = outputRow v weights u' a := mul_left_cancel₀ hn.ne' hr
      simpa [outputRow, mul_sub, sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr hz
  funext i
  exact sub_eq_zero.mp (hkernel i)

/-- The exact (M2) coefficient for *any* vector satisfying the indicial
equations. The proved uniqueness identifies the vector before evaluation.
This is a polynomial, not a Puiseux-convergence, assertion. -/
theorem firstOutputCoefficient {d L r : ℕ} (shape : L+r+1=d)
    (v weights : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < weights i)
    (p : ℝ[X]) (hm : p.Monic) (hd : p.natDegree = r) (orth : OrthogonalBelow v weights p)
    (E datum : ℝ) (hE : ((2*d-1 : ℕ) : ℝ) ≤ E)
    (u : Fin d → ℝ) (Hs : PureData v weights u L r E datum) :
    fallingFactor E (d+r) * outputRow v weights u r =
     weightedPair v weights p p * fallingFactor (E-L) (2*r+1) * datum := by
  have hL : (L : ℝ) ≤ E := le_trans (Nat.cast_le.mpr (by omega)) hE
  have hcanon := solutionVector_pureData shape v weights hv p hm hd orth E datum hL
  rw [pureData_unique shape v weights hv hw E datum hE Hs hcanon]
  unfold solutionVector
  rw [outputRow_scale v weights (fun i => p.eval (v i)), eval_outputRow]
  have hmom := monic_moment_eq_squared_norm v weights p hm orth
  rw [hd] at hmom
  rw [hmom, show d+r = L+(2*r+1) by omega, fallingFactor_add]
  have hnz := (fallingFactor_pos hL).ne'
  field_simp
  ring

/-- Existence and uniqueness of the pure indicial vector, together with
its exact positive multiplier. Only the node, weight, degree and exponent
conditions of the manuscript are inputs. -/
theorem pureIndicialMode {d L r : ℕ} (shape : L+r+1=d)
    (v weights : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < weights i)
    (E datum : ℝ) (hE : ((2*d-1 : ℕ) : ℝ) ≤ E) :
    ∃ p : ℝ[X], p.Monic ∧ p.natDegree = r ∧ OrthogonalBelow v weights p ∧
      0 < weightedPair v weights p p * fallingFactor (E-L) (2*r+1) ∧
      (∃! u : Fin d → ℝ, PureData v weights u L r E datum) ∧
      ∀ u, PureData v weights u L r E datum →
        fallingFactor E (d+r) * outputRow v weights u r =
          weightedPair v weights p p * fallingFactor (E-L) (2*r+1) * datum := by
  have hr : r < Fintype.card (Fin d) := by simpa using (show r < d by omega)
  obtain ⟨p, hm, hd, ho⟩ := exists_monic_orthogonal v weights hv hw r hr.le
  refine ⟨p, hm, hd, ho, ?_, ?_, ?_⟩
  · have hsum : ((L+(2*r+1) : ℕ) : ℝ) ≤ E := le_trans (Nat.cast_le.mpr (by omega)) hE
    rw [Nat.cast_add] at hsum
    have hes : ((2*r+1 : ℕ) : ℝ) ≤ E - ↑L := by
      apply le_sub_iff_add_le.mpr
      rw [add_comm]
      exact hsum
    exact mul_pos (squared_norm_pos v weights hv hw p hm.ne_zero (hd ▸ hr))
      (fallingFactor_pos hes)
  · have hL : (L : ℝ) ≤ E := le_trans (Nat.cast_le.mpr (by omega)) hE
    have hc := solutionVector_pureData shape v weights hv p hm hd ho E datum hL
    exact ⟨_, hc, fun _ h => pureData_unique shape v weights hv hw E datum hE h hc⟩
  · exact firstOutputCoefficient shape v weights hv hw p hm hd ho E datum hE

end
end MixedLoewner.PureMode
