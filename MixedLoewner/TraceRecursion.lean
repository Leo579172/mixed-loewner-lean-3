import MixedLoewner.PureMode
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniqueness and convergence for the triangular coefficient recursion in (M1)

Two general lemmas used in ramified trace inversion are proved here. Invertible
indicial blocks give a unique formal solution of any lower-triangular recurrence.
A convolution bound with analytic (geometrically bounded) data then implies
an explicit geometric bound on that solution and absolute convergence on a
smaller disk. Identification of the actual curved differential system with
this recurrence and verification of its constants are separate hypotheses.
-/
namespace MixedLoewner.TraceRecursion
open MixedLoewner.Interpolation MixedLoewner.Moments
open scoped BigOperators

/-- The previous coefficients at level n are indexed by Fin n. -/
noncomputable def coefficients {V : Type*} (forward : ℕ → V → V)
    (bij : ∀ n, Function.Bijective (forward n))
    (rhs : (n : ℕ) → (Fin n → V) → V) : ℕ → V := fun n =>
  Nat.strongRecOn' n fun n prev =>
    (Equiv.ofBijective _ (bij n)).symm (rhs n (fun j => prev j j.isLt))

theorem coefficients_equation {V : Type*} (forward : ℕ → V → V)
    (bij : ∀ n, Function.Bijective (forward n))
    (rhs : (n : ℕ) → (Fin n → V) → V) (n : ℕ) :
    forward n (coefficients forward bij rhs n) =
      rhs n (fun j => coefficients forward bij rhs j) := by
  unfold coefficients
  rw [Nat.strongRecOn'_beta]
  exact (Equiv.ofBijective _ (bij n)).apply_symm_apply _

theorem unique_formal_coefficients {V : Type*} (forward : ℕ → V → V)
    (bij : ∀ n, Function.Bijective (forward n))
    (rhs : (n : ℕ) → (Fin n → V) → V) :
    ∃! u : ℕ → V, ∀ n, forward n (u n) = rhs n (fun j => u j) := by
  refine ⟨coefficients forward bij rhs, coefficients_equation forward bij rhs, ?_⟩
  intro u hu
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply (bij n).injective
    rw [hu n, coefficients_equation forward bij rhs n]
    apply congrArg (rhs n)
    funext j
    exact ih j j.isLt

/-- Multiplication of each trace row by its nonzero leading derivative
factor preserves bijectivity. -/
theorem scaledIndicial_bijective {d r : ℕ} (hr : r ≤ d) (v weights : Fin d → ℝ)
    (hv : Function.Injective v) (hw : ∀ i, 0 < weights i)
    (E : ℝ) (rowOrder : Fin d → ℕ) (horder : ∀ i, (rowOrder i : ℝ) ≤ E) :
    Function.Bijective (fun u : Fin d → ℝ => fun i =>
      fallingFactor E (rowOrder i) * (characteristicMatrix v weights r).mulVec u i) := by
  classical
  let M := characteristicMatrix v weights r
  have hm : IsUnit M := characteristicMatrix_isUnit hr v weights hv hw
  have hn (i : Fin d) : fallingFactor E (rowOrder i) ≠ 0 :=
    (fallingFactor_pos (horder i)).ne'
  constructor
  · intro a b h
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hm)
    funext i
    exact mul_left_cancel₀ (hn i) (congrFun h i)
  · intro b
    obtain ⟨a, ha⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hm)
      (fun i => b i / fallingFactor E (rowOrder i))
    refine ⟨a, ?_⟩
    funext i
    change fallingFactor E (rowOrder i) * (characteristicMatrix v weights r).mulVec a i = b i
    rw [show (characteristicMatrix v weights r).mulVec a i =
        b i / fallingFactor E (rowOrder i) from congrFun ha i]
    field_simp [hn i]

private theorem geometric_row_sum (A : ℝ) (n : ℕ) :
    1 + ∑ j ∈ Finset.range n, A * (1+A)^j = (1+A)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, pow_succ]
    ring

/-- If the forcing and convolution coefficients grow at most geometrically,
the solution grows at most geometrically as well. No division is required,
so zero constants are allowed. -/
theorem convolution_bound {u a b : ℕ → ℝ} {A B R : ℝ}
    (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hu : ∀ j, 0 ≤ u j)
    (asize : ∀ i, i ≠ 0 → a i ≤ A * R^i)
    (bsize : ∀ n, b n ≤ B * R^n)
    (rec : ∀ n, u n ≤ b n + ∑ j ∈ Finset.range n, a (n-j) * u j) :
    ∀ n, u n ≤ B * (R * (1+A))^n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have term (j : ℕ) (hj : j ∈ Finset.range n) :
        a (n-j)*u j ≤ B*R^n * (A*(1+A)^j) := by
      have hjn := Finset.mem_range.mp hj
      calc
        _ ≤ (A*R^(n-j)) * (B*(R*(1+A))^j) :=
          mul_le_mul (asize _ (by omega)) (ih j hjn) (hu j) (mul_nonneg hA (pow_nonneg hR _))
        _ = B*(R^(n-j)*R^j) * (A*(1+A)^j) := by rw [mul_pow]; ring
        _ = _ := by rw [← pow_add, show n-j+j = n by omega]
    calc
      u n ≤ _ := rec n
      _ ≤ B*R^n + ∑ j ∈ Finset.range n, B*R^n * (A*(1+A)^j) :=
        add_le_add (bsize _) (Finset.sum_le_sum term)
      _ = B*R^n * (1 + ∑ j ∈ Finset.range n, A*(1+A)^j) := by
        rw [← Finset.mul_sum, mul_add, mul_one]
      _ = _ := by rw [geometric_row_sum, mul_pow]; ring

/-- Absolute convergence of the scalar majorant on every smaller radius.
Apply to coefficient norms to bound a vector-valued power series. -/
theorem summable_of_convolution {u a b : ℕ → ℝ} {A B R t : ℝ}
    (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hu : ∀ j, 0 ≤ u j)
    (asize : ∀ i, i ≠ 0 → a i ≤ A * R^i)
    (bsize : ∀ n, b n ≤ B * R^n)
    (rec : ∀ n, u n ≤ b n + ∑ j ∈ Finset.range n, a (n-j) * u j)
    (ht : 0 ≤ t) (hs : R*(1+A)*t < 1) :
    Summable (fun n : ℕ => u n * t^n) := by
  have hn : 0 ≤ R*(1+A)*t := mul_nonneg (mul_nonneg hR (add_nonneg zero_le_one hA)) ht
  have hg := (summable_geometric_of_lt_one hn hs).mul_left B
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (hu n) (pow_nonneg ht n)) _ hg
  intro n
  calc
    u n*t^n ≤ (B*(R*(1+A))^n)*t^n :=
      mul_le_mul_of_nonneg_right (convolution_bound hA hR hu asize bsize rec n) (pow_nonneg ht _)
    _ = B*(R*(1+A)*t)^n := by rw [mul_pow (R*(1+A)) t]; ring

end MixedLoewner.TraceRecursion
