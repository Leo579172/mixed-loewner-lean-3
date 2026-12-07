import MixedLoewner.KernelMomentTransform

/-! # Pairing a polynomial with the signed moment density -/
noncomputable section
open Polynomial Finset MeasureTheory
open scoped BigOperators
namespace MixedLoewner.KernelMoment

theorem polynomial_pair_integrable (w : ℝ → ℝ) (q R : ℝ[X]) {n : ℕ}
    (hi : MomentsIntegrable w q n) (hR : R.natDegree ≤ n) :
    Integrable (fun t : ℝ => R.eval t*q.eval t*w t) := by
  have he : (fun t : ℝ => R.eval t*q.eval t*w t) =
      fun t => ∑ j ∈ range (n+1),R.coeff j*(t^j*q.eval t*w t) := by
    funext t
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hR),sum_mul,sum_mul]
    apply sum_congr rfl
    intros
    ring
  rw [he]
  exact integrable_finset_sum _ (fun j hj =>
    (hi j (Nat.le_of_lt_succ (mem_range.mp hj))).const_mul _)

theorem polynomial_pair_integral (w : ℝ → ℝ) (q R : ℝ[X]) {n : ℕ}
    (hi : MomentsIntegrable w q n) (hR : R.natDegree ≤ n) :
    (∫ t : ℝ, R.eval t*q.eval t*w t) =
      ∑ j ∈ range (n+1),R.coeff j*moment w q j := by
  have he : (fun t : ℝ => R.eval t*q.eval t*w t) =
      fun t => ∑ j ∈ range (n+1),R.coeff j*(t^j*q.eval t*w t) := by
    funext t
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hR),sum_mul,sum_mul]
    apply sum_congr rfl
    intros
    ring
  rw [he,integral_finset_sum _ (fun j hj =>
    (hi j (Nat.le_of_lt_succ (mem_range.mp hj))).const_mul _)]
  simp only [integral_const_mul,moment]

/-- A pure-power output forces the signed moments to be evaluation at one
point, up to a common scalar. -/
theorem moments_of_transform_eq_purePower (w : ℝ → ℝ) (q : ℝ[X]) (n : ℕ)
    (a c : ℝ) (hP : transform w q n = C a*(X-C c)^n) :
    ∀ j ≤ n, moment w q j = a*c^j := by
  intro j hj
  have hc := congrArg (fun p : ℝ[X] => p.coeff (n-j)) hP
  dsimp only at hc
  rw [transform_coeff w q (Nat.sub_le _ _), Nat.sub_sub_self hj,
    Polynomial.coeff_C_mul] at hc
  have hsub : (X-C c : ℝ[X]) = X+C (-c) := by simp [sub_eq_add_neg]
  rw [hsub,Polynomial.coeff_X_add_C_pow,Nat.sub_sub_self hj,
    show (-c)^j = (-1 : ℝ)^j*c^j by rw [neg_eq_neg_one_mul,mul_pow]] at hc
  have hsign : (-1 : ℝ)^((n-j)+n) = (-1 : ℝ)^j := by
    rw [neg_one_pow_eq_pow_mod_two ((n-j)+n),neg_one_pow_eq_pow_mod_two j]
    congr 1
    omega
  rw [hsign] at hc
  have hn : (n.choose (n-j) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (Nat.sub_le _ _)))
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j (by norm_num : (-1:ℝ)≠0)) hn)
  calc
    _ = a*((-1 : ℝ)^j*c^j*(n.choose (n-j) : ℝ)) := hc
    _ = _ := by ring

/-- Consequently a test polynomial vanishing at that point is orthogonal to
the signed density. -/
theorem pairing_zero_of_transform_eq_purePower (w : ℝ → ℝ) (q R : ℝ[X]) {n : ℕ}
    (hi : MomentsIntegrable w q n) (hR : R.natDegree ≤ n) (a c : ℝ)
    (hP : transform w q n = C a*(X-C c)^n) (hc : R.eval c = 0) :
    (∫ t : ℝ, R.eval t*q.eval t*w t) = 0 := by
  rw [polynomial_pair_integral w q R hi hR]
  calc
    _ = a*∑ j ∈ range (n+1),R.coeff j*c^j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [moments_of_transform_eq_purePower w q n a c hP j
        (Nat.le_of_lt_succ (mem_range.mp hj))]
      ring
    _ = a*R.eval c := by rw [← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hR)]
    _ = 0 := by rw [hc,mul_zero]

end MixedLoewner.KernelMoment
