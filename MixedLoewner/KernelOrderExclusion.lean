import MixedLoewner.KernelFixedSign
import MixedLoewner.KernelMomentPairing

/-!
# Excluding maximal order at a sign-changing root

Lemma 6.2(c), expressed without asymptotic notation.  If the transform had
maximal order at the chosen root, its moments would be evaluation at that
point.  The product of all odd-order real factors is a test polynomial
vanishing there; its product with the density has constant sign, contradicting
positivity of the integral.
-/
noncomputable section
open Polynomial Finset MeasureTheory
open scoped BigOperators
namespace MixedLoewner.KernelMoment

/-- One copy of every sign-changing real factor. -/
def oddRootCanceller (q : ℝ[X]) : ℝ[X] :=
  ∏ c ∈ oddRootSupport q, (X-C c)

theorem oddRootCanceller_ne_zero (q : ℝ[X]) : oddRootCanceller q ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun c _ => X_sub_C_ne_zero c)

theorem oddRootCanceller_natDegree (q : ℝ[X]) :
    (oddRootCanceller q).natDegree = (oddRootSupport q).card := by
  rw [oddRootCanceller,Polynomial.natDegree_prod _ _ (fun c _ => X_sub_C_ne_zero c)]
  simp

theorem oddRootCanceller_rootMultiplicity (q : ℝ[X]) (x : ℝ) :
    (oddRootCanceller q).rootMultiplicity x = if x ∈ oddRootSupport q then 1 else 0 := by
  classical
  rw [← Polynomial.count_roots,oddRootCanceller,Polynomial.roots_prod_X_sub_C]
  exact Multiset.count_eq_of_nodup (oddRootSupport q).nodup

theorem oddRootCanceller_eval_zero (q : ℝ[X]) (c : ℝ) (hc : c ∈ oddRootSupport q) :
    (oddRootCanceller q).eval c = 0 := by
  classical
  rw [oddRootCanceller,Polynomial.eval_prod]
  exact Finset.prod_eq_zero hc (by simp)

theorem oddRootCanceller_mul_no_oddRoots (q : ℝ[X]) (hq : q ≠ 0) :
    oddRootSupport (oddRootCanceller q*q) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro x hx
  rw [mem_oddRootSupport,rootMultiplicity_mul (mul_ne_zero (oddRootCanceller_ne_zero q) hq),
    oddRootCanceller_rootMultiplicity] at hx
  by_cases hm : x ∈ oddRootSupport q
  · rw [if_pos hm] at hx
    have ho := Nat.odd_iff.mp ((mem_oddRootSupport q x).mp hm)
    have hnew := Nat.odd_iff.mp hx
    omega
  · rw [if_neg hm,zero_add] at hx
    exact hm ((mem_oddRootSupport q x).mpr hx)

/-- A polynomial with degree at most `n` and order at least `n` is a scalar
multiple of the corresponding pure power. -/
theorem eq_purePower_of_order_ge_degreeBound (P : ℝ[X]) (hp : P ≠ 0)
    (n : ℕ) (hn : P.natDegree ≤ n) (c : ℝ) (hc : n ≤ P.rootMultiplicity c) :
    ∃ a : ℝ, a ≠ 0 ∧ P = C a*(X-C c)^n := by
  obtain ⟨R,hR,hnR⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp c
  have hR0 : R ≠ 0 := fun h => hnR (by rw [h]; exact dvd_zero _)
  have hdeg : P.natDegree = P.rootMultiplicity c + R.natDegree := by
    conv_lhs => rw [hR]
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero c)) hR0,
      natDegree_pow,natDegree_X_sub_C,mul_one]
  have hc' : P.rootMultiplicity c = n := by omega
  have hdegR : R.natDegree = 0 := by omega
  have hcoeff : R.coeff 0 ≠ 0 := by
    intro hz
    apply hR0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdegR,hz,map_zero]
  refine ⟨R.coeff 0,hcoeff,?_⟩
  rw [hR,hc',Polynomial.eq_C_of_natDegree_eq_zero hdegR,mul_comm]
  simp

/-- The required order exclusion at any sign-changing root when there are
fewer sign changes than the transform exponent. -/
theorem transform_rootMultiplicity_lt_at_signChange
    (w : ℝ → ℝ) (hw : Continuous w) (hwpos : ∀ t, 0 < w t)
    (q : ℝ[X]) (hq : q ≠ 0) {n : ℕ} (hi : MomentsIntegrable w q n)
    (hP : transform w q n ≠ 0) (hv : (oddRootSupport q).card < n)
    (c : ℝ) (hc : c ∈ oddRootSupport q) :
    (transform w q n).rootMultiplicity c < n := by
  by_contra hge
  have hge' : n ≤ (transform w q n).rootMultiplicity c := Nat.le_of_not_gt hge
  obtain ⟨a,ha,hpure⟩ := eq_purePower_of_order_ge_degreeBound (transform w q n) hP n
    (transform_natDegree_le w q n) c hge'
  let R := oddRootCanceller q
  have hR : R.natDegree ≤ n := by rw [oddRootCanceller_natDegree]; exact hv.le
  have hir := polynomial_pair_integrable w q R hi hR
  have hnz := integral_ne_zero_of_no_oddRoots w hw hwpos (R*q)
    (mul_ne_zero (oddRootCanceller_ne_zero q) hq)
    (oddRootCanceller_mul_no_oddRoots q hq) (by simpa only [eval_mul] using hir)
  have hz := pairing_zero_of_transform_eq_purePower w q R hi hR a c hpure
    (oddRootCanceller_eval_zero q c hc)
  apply hnz
  simpa only [eval_mul] using hz

end MixedLoewner.KernelMoment
