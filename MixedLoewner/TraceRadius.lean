import MixedLoewner.TraceNorm
import Mathlib.Topology.Algebra.Ring.Real

/-! # A common radius for the normalized trace estimates

The nonconstant part of a geometric majorant at ratio `x ≤ 1/2` has norm at
most `2x`, uniformly in the cutoff. Continuity of the finite power then makes
the off-diagonal multiplier as small as required. -/
open Filter Set
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

private theorem geometric_tail_half {x : ℝ} (hx : 0 ≤ x) (hs : x ≤ 1/2) (n : ℕ) :
    ∑ j ∈ Finset.range n, x^(n-j) ≤ 2*x := by
  induction n with
  | zero => simp [hx]
  | succ n ih =>
    have he : ∑ j ∈ Finset.range (n+1), x^(n+1-j) =
        x * (∑ j ∈ Finset.range n, x^(n-j)) + x := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        have hje := Finset.mem_range.mp hj
        rw [show n+1-j = (n-j)+1 by omega, pow_succ']
      · simp
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left ih hx, mul_le_mul_of_nonneg_right hs hx]

/-- One radius works for all multiplier sequences with the stated geometric
majorant, all coefficient indices, and the full finite set of derivative orders. -/
theorem exists_small_radius {d : ℕ} (h : Fin d → ℕ → ℝ) {A R : ℝ}
    (hA : 0 < A) (hR : 0 < R) (L : ℝ) (S : ℕ)
    (hh : ∀ i n, |h i n| ≤ A*R^n) :
    ∃ t δ : ℝ, 0 < t ∧ 0 ≤ δ ∧ R*t ≤ 1 ∧ (∀ i, TailBound (h i) t δ) ∧
      L*((1+δ)^S-1) ≤ 1/2 := by
  let f (u : ℝ) := L*((1+u)^S-1)
  have hfc : Continuous f := by dsimp [f]; fun_prop
  have hf0 : f 0 < 1/2 := by simp [f]
  have hlim : ∀ᶠ u in 𝓝 (0:ℝ), f u < 1/2 :=
    (isOpen_lt hfc continuous_const).mem_nhds hf0
  obtain ⟨r, hr, he⟩ := Metric.eventually_nhds_iff.mp hlim
  let δ := r/2
  have hδ : 0 < δ := half_pos hr
  have hsmall : f δ ≤ 1/2 := (he (y := δ) (by simp [Real.dist_eq, abs_of_pos hδ]; exact half_lt_self hr)).le
  let x := min (1/2 : ℝ) (δ/(2*A))
  have hx : 0 < x := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hxhalf : x ≤ 1/2 := min_le_left _ _
  have hxδ : x*(2*A) ≤ δ := (le_div_iff₀ (by positivity : 0 < 2*A)).mp (min_le_right _ _)
  let t := x/R
  have ht : 0 < t := div_pos hx hR
  have hprod : R*t = x := by dsimp [t]; field_simp
  refine ⟨t, δ, ht, hδ.le, by rw [hprod]; linarith, ?_, hsmall⟩
  intro i n
  calc
    _ ≤ ∑ j ∈ Finset.range n, A*x^(n-j) := by
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ (A*R^(n-j))*t^(n-j) := mul_le_mul_of_nonneg_right (hh i (n-j)) (pow_nonneg ht.le _)
        _ = _ := by rw [mul_assoc, ← mul_pow, hprod]
    _ = A * ∑ j ∈ Finset.range n, x^(n-j) := (Finset.mul_sum ..).symm
    _ ≤ A*(2*x) := mul_le_mul_of_nonneg_left (geometric_tail_half hx.le hxhalf n) hA.le
    _ ≤ δ := by linarith

end
end MixedLoewner.RamifiedTrace
