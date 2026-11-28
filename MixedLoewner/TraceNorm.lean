import MixedLoewner.RamifiedMajorant

/-! # Weighted coefficient norm of the strictly lower characteristic derivative

Multiplication by a unit series has a small off-diagonal contribution after
shrinking the radius. The estimate below is uniform in the coefficient index.
-/
open MixedLoewner.Moments
open scoped BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- Bound on the nonconstant multiplier coefficients at radius `t`. -/
def TailBound (h : ℕ → ℝ) (t δ : ℝ) : Prop :=
  ∀ n, ∑ j ∈ Finset.range n, |h (n-j)| * t^(n-j) ≤ δ

theorem weighted_cauchy_bound (h u : ℕ → ℝ) {t δ C : ℝ} (ht : 0 ≤ t)
    (hδ : 0 ≤ δ) (hC : 0 ≤ C) (h₀ : h 0 = 1) (tail : TailBound h t δ)
    (s n : ℕ) (hu : ∀ j ≤ n, |u j| * t^j ≤ C) :
    cauchyMajorant h u s n * t^n ≤ |u n| * t^n + C * ((1+δ)^s-1) := by
  induction s generalizing n with
  | zero => simp [cauchyMajorant]
  | succ s ih =>
    have Cpos : 0 ≤ C*(1+δ)^s := mul_nonneg hC (pow_nonneg (add_nonneg zero_le_one hδ) _)
    have lower (j : ℕ) (hj : j ∈ Finset.range n) :
        (|h (n-j)| * cauchyMajorant h u s j)*t^n ≤
          (|h (n-j)| * t^(n-j))*(C*(1+δ)^s) := by
      have hjn := (Finset.mem_range.mp hj).le
      have hb := ih j (fun k hk => hu k (hk.trans hjn))
      have hupper : cauchyMajorant h u s j * t ^ j ≤ C * (1+δ)^s := by
        calc
          _ ≤ C + C*((1+δ)^s-1) := hb.trans (add_le_add_right (hu j hjn) _)
          _ = _ := by ring
      calc
        _ = (|h (n-j)| *t^(n-j))*(cauchyMajorant h u s j*t^j) := by
          rw [show n = (n-j)+j from (Nat.sub_add_cancel hjn).symm] at ⊢
          simp only [Nat.add_sub_cancel, pow_add]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hupper (mul_nonneg (abs_nonneg _) (pow_nonneg ht _))
    have hs : (∑ j ∈ Finset.range n, (|h (n-j)| * cauchyMajorant h u s j)*t^n) ≤
        δ*(C*(1+δ)^s) :=
      (Finset.sum_le_sum lower).trans (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (tail n) Cpos)
    simp only [cauchyMajorant, Finset.sum_range_succ, Nat.sub_self, h₀, abs_one, one_mul, add_mul,
      Finset.sum_mul]
    calc
      _ ≤ δ*(C*(1+δ)^s) + (|u n| *t^n + C*((1+δ)^s-1)) := add_le_add hs (ih n hu)
      _ = _ := by rw [pow_succ]; ring

/-- Upon division by the positive diagonal falling factorial, the off-diagonal
part of the characteristic row has a small norm at the chosen radius. -/
theorem normalized_previous_bound (e : ℕ) (E : ℝ) (h u : ℕ → ℝ) {t δ C : ℝ}
    (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hC : 0 ≤ C) (h₀ : h 0 = 1) (tail : TailBound h t δ)
    (s : ℕ) (hs : (s : ℝ) ≤ E) (n : ℕ) (hu : ∀ j ≤ n, |u j| * t^j ≤ C) (hn : u n = 0) :
    |iterated e E h u s n| * t^n / fallingFactor (E+(n : ℝ)/e) s ≤ C*((1+δ)^s-1) := by
  have hpos := fallingFactor_pos (hs.trans (le_add_of_nonneg_right
    (div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg e))))
  have hc := weighted_cauchy_bound h u ht hδ hC h₀ tail s n hu
  rw [hn, abs_zero, zero_mul, zero_add] at hc
  rw [div_le_iff₀ hpos]
  calc
    _ ≤ (fallingFactor (E+(n : ℝ)/e) s * cauchyMajorant h u s n) * t^n :=
      mul_le_mul_of_nonneg_right (iterated_abs_le e E h u s hs n) (pow_nonneg ht _)
    _ = (cauchyMajorant h u s n * t^n) * fallingFactor (E+(n : ℝ)/e) s := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hpos.le

end
end MixedLoewner.RamifiedTrace
