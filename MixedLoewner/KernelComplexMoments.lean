import MixedLoewner.KernelMomentTransform

/-! # Complex evaluation and derivatives of the moment transform -/
noncomputable section
open Polynomial Finset MeasureTheory Complex
open scoped BigOperators
namespace MixedLoewner.KernelMoment

theorem complex_transform_integrable (w : ℝ → ℝ) (q : ℝ[X]) (n : ℕ)
    (hi : MomentsIntegrable w q n) (x : ℂ) :
    Integrable (fun t : ℝ => (x-(t:ℂ))^n*(q.eval t*w t : ℝ)) := by
  have he : (fun t : ℝ => (x-(t:ℂ))^n*(q.eval t*w t : ℝ)) =
      fun t => ∑ k ∈ range (n+1),
        ((-1:ℂ)^(k+n)*x^k*(n.choose k : ℂ))*
          ((t^(n-k)*q.eval t*w t : ℝ):ℂ) := by
    funext t
    rw [sub_pow,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    push_cast
    ring
  rw [he]
  exact integrable_finset_sum _ (fun k hk =>
    ((hi (n-k) (Nat.sub_le _ _)).ofReal).const_mul _)

/-- Complexifying the coefficients gives the same integral at every complex
argument, not merely on the real axis. -/
theorem complex_transform_eval (w : ℝ → ℝ) (q : ℝ[X]) (n : ℕ)
    (hi : MomentsIntegrable w q n) (x : ℂ) :
    ((transform w q n).map ofRealHom).eval x =
      ∫ t : ℝ, (x-(t:ℂ))^n*(q.eval t*w t : ℝ) := by
  have he : (fun t : ℝ => (x-(t:ℂ))^n*(q.eval t*w t : ℝ)) =
      fun t => ∑ k ∈ range (n+1),
        ((-1:ℂ)^(k+n)*x^k*(n.choose k : ℂ))*
          ((t^(n-k)*q.eval t*w t : ℝ):ℂ) := by
    funext t
    rw [sub_pow,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    push_cast
    ring
  rw [he,integral_finset_sum _ (fun k hk =>
    ((hi (n-k) (Nat.sub_le _ _)).ofReal).const_mul _)]
  simp only [integral_const_mul,integral_ofReal]
  simp only [transform,Polynomial.map_sum,Polynomial.map_monomial,
    eval_finset_sum,eval_monomial,ofRealHom_eq_coe,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one,
    Complex.ofReal_natCast,moment]
  apply Finset.sum_congr rfl
  intro k hk
  have hint : (∫ t : ℝ, (t:ℂ)^(n-k)*((q.eval t:ℝ):ℂ)*(w t:ℂ)) =
      (((∫ t : ℝ,t^(n-k)*q.eval t*w t):ℝ):ℂ) := by
    simpa only [Complex.ofReal_mul,Complex.ofReal_pow] using
      (integral_complex_ofReal (μ := volume) (f := fun t : ℝ => t^(n-k)*q.eval t*w t))
  rw [hint]
  ring

theorem transform_iterated_derivative (w : ℝ → ℝ) (q : ℝ[X]) (n k : ℕ) (hk : k ≤ n) :
    (derivative^[k]) (transform w q n) =
      C (n.descFactorial k : ℝ)*transform w q (n-k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih (by omega),derivative_C_mul]
    have he : n-k = (n-(k+1))+1 := by omega
    rw [he,transform_derivative,Nat.descFactorial_succ]
    push_cast
    have hcast : ((n-k : ℕ):ℝ) = (n-(k+1) : ℕ)+1 := by exact_mod_cast he
    rw [hcast,map_mul]
    ring

theorem iterated_derivative_map (P : ℝ[X]) (k : ℕ) :
    (derivative^[k]) (P.map ofRealHom) = ((derivative^[k]) P).map ofRealHom := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply',ih,Polynomial.derivative_map]

theorem complex_transform_iterated_derivative_eval
    (w : ℝ → ℝ) (q : ℝ[X]) (n k : ℕ) (hk : k ≤ n)
    (hi : MomentsIntegrable w q n) (x : ℂ) :
    ((derivative^[k]) ((transform w q n).map ofRealHom)).eval x =
      (n.descFactorial k : ℂ)*
        ∫ t : ℝ, (x-(t:ℂ))^(n-k)*(q.eval t*w t : ℝ) := by
  rw [iterated_derivative_map,transform_iterated_derivative w q n k hk]
  simp only [Polynomial.map_mul,Polynomial.map_C,eval_mul,eval_C,ofRealHom_eq_coe,
    Complex.ofReal_natCast]
  rw [complex_transform_eval w q (n-k) (hi.mono (Nat.sub_le _ _)) x]

end MixedLoewner.KernelMoment
