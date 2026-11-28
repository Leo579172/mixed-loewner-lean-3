import MixedLoewner.RamifiedTrace

/-! # A scalar majorant for each iterated characteristic derivative

The loss from differentiating a ramified series is absorbed by the same
falling factorial as the diagonal. What remains is an ordinary Cauchy
product of nonnegative coefficient sequences.
-/
open MixedLoewner.Moments MixedLoewner.PureMode
open scoped BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

theorem fallingFactor_mono_base {w W : ℝ} {s : ℕ} (hs : (s : ℝ) ≤ w) (hw : w ≤ W) :
    fallingFactor w s ≤ fallingFactor W s := by
  apply Finset.prod_le_prod
  · intro j hj
    have hj' : (j : ℝ) < (s : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
    exact sub_nonneg.mpr (hj'.le.trans hs)
  · intro j _
    exact sub_le_sub_right hw _

theorem fallingFactor_ratio_le_one {w W : ℝ} {j s : ℕ} (hjs : j ≤ s)
    (hs : (s : ℝ) ≤ w) (hw : w ≤ W) :
    |fallingFactor w j| / fallingFactor W s ≤ 1 := by
  have hj : (j : ℝ) ≤ w := (Nat.cast_le.mpr hjs).trans hs
  rw [abs_of_pos (fallingFactor_pos hj), div_le_one (fallingFactor_pos (hs.trans hw))]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjs
  rw [fallingFactor_add]
  have htail : 1 ≤ fallingFactor (W-j) k := by
    change 1 ≤ ∏ i ∈ Finset.range k, (W - j - (i : ℝ))
    calc
      1 = ∏ _i ∈ Finset.range k, (1 : ℝ) := by simp
      _ ≤ _ := by
        apply Finset.prod_le_prod (fun _ _ => zero_le_one)
        intro i hi
        have hi' : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
        push_cast at hs
        linarith
  exact (fallingFactor_mono_base hj hw).trans
    (le_mul_of_one_le_right (fallingFactor_pos (hj.trans hw)).le htail)

/-- Cauchy convolution of `s` copies of the absolute multiplier with the
absolute input. This recurrence contains no derivative weights. -/
def cauchyMajorant (h u : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun n => |u n|
  | s+1 => fun n => ∑ j ∈ Finset.range (n+1), |h (n-j)| * cauchyMajorant h u s j

theorem cauchyMajorant_nonneg (h u : ℕ → ℝ) (s n : ℕ) :
    0 ≤ cauchyMajorant h u s n := by
  induction s generalizing n with
  | zero => exact abs_nonneg _
  | succ s ih => exact Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (ih j))

/-- Uniform bound for the actual coefficient of the iterated differential
operator, including all higher terms of the variable multiplier. -/
theorem iterated_abs_le (e : ℕ) (E : ℝ) (h u : ℕ → ℝ) (s : ℕ)
    (hs : (s : ℝ) ≤ E) (n : ℕ) :
    |iterated e E h u s n| ≤ fallingFactor (E+(n : ℝ)/e) s * cauchyMajorant h u s n := by
  have exponent (j : ℕ) : E ≤ E + (j : ℝ)/e :=
    le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  induction s generalizing n with
  | zero => simp [iterated, fallingFactor, cauchyMajorant]
  | succ s ih =>
    have hs' : (s : ℝ) ≤ E := by push_cast at hs; linarith
    simp only [iterated, cauchyMajorant, Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j hj
    have hjn := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have wmono : E+(j : ℝ)/e ≤ E+(n : ℝ)/e :=
      add_le_add_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr hjn) (Nat.cast_nonneg _)) _
    have ht := sub_nonneg.mpr (hs'.trans (exponent j))
    rw [abs_mul, abs_mul, abs_of_nonneg ht]
    calc
      _ ≤ |h (n-j)| * (E+(j : ℝ)/e-s) *
          (fallingFactor (E+(j : ℝ)/e) s * cauchyMajorant h u s j) :=
        mul_le_mul_of_nonneg_left (ih hs' j) (mul_nonneg (abs_nonneg _) ht)
      _ = fallingFactor (E+(j : ℝ)/e) (s+1) * (|h (n-j)| * cauchyMajorant h u s j) := by
        simp only [fallingFactor, Finset.prod_range_succ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (fallingFactor_mono_base (hs.trans (exponent j)) wmono)
        (mul_nonneg (abs_nonneg _) (cauchyMajorant_nonneg _ _ _ _))

end
end MixedLoewner.RamifiedTrace
