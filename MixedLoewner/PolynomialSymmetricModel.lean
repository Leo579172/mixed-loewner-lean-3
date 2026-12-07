import MixedLoewner.PolynomialMultiplicityRolle
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-! # The symmetric perturbation in the polynomial model

We use the polynomial family of Lemma 14.3, choosing its distinct real
parameters symmetrically. Its a-th derivative is then even with positive
coefficients for a small positive parameter. Consequently it has no real
zeros. Multiplicity Rolle and ordered Rolle give the exact simple-root
counts required in the paper, replacing its two-scale Rouché verification.
-/
noncomputable section
open Polynomial Filter Set Finset
open scoped Topology BigOperators
namespace MixedLoewner.PolynomialModel

/-- Positivity of the high coefficients of Q makes the indicated derivative
of x^ε Q(x²) strictly positive on the entire real line. -/
theorem even_derivative_positive (ε s : ℕ) (Q : ℝ[X])
    (nonneg : ∀ j, s≤j → 0≤Q.coeff j) (positive : 0<Q.coeff s) (x : ℝ) :
    0<((derivative^[ε+2*s]) (X^ε * expand ℝ 2 Q)).eval x := by
  let P := X^ε * expand ℝ 2 Q
  let D := (derivative^[ε+2*s]) P
  have coefficient (i : ℕ) : D.coeff i =
      ((i+(ε+2*s)).descFactorial (ε+2*s):ℝ) *
        (if 2 ∣ i+2*s then Q.coeff ((i+2*s)/2) else 0) := by
    dsimp only [D,P]
    rw [coeff_iterate_derivative,nsmul_eq_mul,
      show i+(ε+2*s)=(i+2*s)+ε by omega,coeff_X_pow_mul,coeff_expand (by decide : 0<2)]
  have constant : 0<D.coeff 0 := by
    rw [coefficient]
    simp only [zero_add,Nat.descFactorial_self, dvd_mul_right,ite_true,Nat.mul_div_cancel_left _ (by decide : 0<2)]
    exact mul_pos (by exact_mod_cast Nat.factorial_pos (ε+2*s)) positive
  rw [eval_eq_sum_range]
  apply Finset.sum_pos'
  · intro i hi
    rw [coefficient]
    by_cases div : 2 ∣ i
    · obtain ⟨j,rfl⟩ := div
      rw [show 2*j+2*s=2*(j+s) by ring,if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ (by decide : 0<2)]
      have hp : 0≤x^(2*j) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) j
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (nonneg _ (by omega))) hp
    · have nd : ¬2 ∣ i+2*s := by
        intro h
        apply div
        exact (Nat.dvd_add_iff_left (dvd_mul_right 2 s)).mpr h
      simp only [if_neg nd,mul_zero,zero_mul,le_refl]
  · exact ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _),by simpa using constant⟩

/-- Continuous coefficient dependence in the scaled-root perturbation. -/
theorem scaled_product_coeff_continuous (F : ℝ[X]) (r j : ℕ) :
    Continuous (fun δ : ℝ => ((F.scaleRoots (δ^2))*(X+1)^r).coeff j) := by
  simp only [coeff_mul,coeff_scaleRoots]
  apply continuous_finset_sum
  intro ij hij
  fun_prop

/-- For small positive δ all coefficients from the old origin multiplicity
upwards are positive, including the constant coefficient after a derivatives. -/
theorem exists_scaled_product_high_positive {F : ℝ[X]} (hF : F.Monic) (s r : ℕ)
    (degree : F.natDegree=s) : ∃ δ : ℝ, 0<δ ∧
      (∀ j, s≤j → 0≤((F.scaleRoots (δ^2))*(X+1)^r).coeff j) ∧
      0<((F.scaleRoots (δ^2))*(X+1)^r).coeff s := by
  have origin (j : ℕ) : ((F.scaleRoots ((0:ℝ)^2))*(X+1)^r).coeff (s+j)=(r.choose j:ℝ) := by
    simp only [zero_pow (by decide : (2:ℕ)≠0),scaleRoots_zero,hF.leadingCoeff,degree,one_smul]
    rw [Nat.add_comm s j,coeff_X_pow_mul,coeff_X_add_one_pow]
  have pos (j : Fin (r+1)) : ∀ᶠ δ : ℝ in 𝓝 0,
      0<((F.scaleRoots (δ^2))*(X+1)^r).coeff (s+j.val) := by
    have h0 : 0<((F.scaleRoots ((0:ℝ)^2))*(X+1)^r).coeff (s+j.val) := by
      rw [origin]
      exact_mod_cast Nat.choose_pos (by omega : j.val≤r)
    exact (scaled_product_coeff_continuous F r (s+j.val)).continuousAt.eventually (lt_mem_nhds h0)
  have near : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0<δ ∧ ∀ j : Fin (r+1),
      0<((F.scaleRoots (δ^2))*(X+1)^r).coeff (s+j.val) := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (eventually_all.mpr pos)] with δ hd hh
    exact ⟨hd,hh⟩
  obtain ⟨δ,hδ,hpos⟩ := near.exists
  have hs : (F.scaleRoots (δ^2)).Monic := (monic_scaleRoots_iff _).mpr hF
  have hx : (X+1:ℝ[X]).Monic := by simpa only [C_1] using (monic_X_add_C (1:ℝ))
  have hp : ((X+1)^r:ℝ[X]).Monic := hx.pow r
  have deg : ((F.scaleRoots (δ^2))*(X+1)^r).natDegree=s+r := by
    rw [natDegree_mul hs.ne_zero hp.ne_zero,natDegree_scaleRoots,degree,natDegree_pow]
    rw [show (X+1:ℝ[X]).natDegree=1 by simpa only [C_1] using natDegree_X_add_C (1:ℝ),Nat.mul_one]
  refine ⟨δ,hδ,?_,?_⟩
  · intro j hj
    by_cases le : j≤s+r
    · obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hj
      exact (hpos ⟨q,by omega⟩).le
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  · simpa using hpos ⟨0,by omega⟩

end MixedLoewner.PolynomialModel
