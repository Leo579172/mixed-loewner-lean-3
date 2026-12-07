import MixedLoewner.PolynomialMultiplicityRolle
import MixedLoewner.PolarMultiplicity
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor

/-! # Real-root conservation under projective inversion

These algebraic lemmas turn the endpoint form of rational Rolle's theorem
in Lemma 6.2 into the ordinary multiplicity Rolle theorem for a polynomial
in the reciprocal coordinate.
-/
noncomputable section
open Polynomial Finset
open scoped BigOperators
namespace MixedLoewner.KernelMoment

private theorem reverse_linear (a : ℝ) :
    (X-C a : ℝ[X]).reverse = 1-C a*X := by
  simp [Polynomial.reverse,natDegree_X_sub_C,reflect_sub,reflect_C]

private theorem reverse_linear_roots_card (a : ℝ) :
    ((X-C a : ℝ[X]).reverse).roots.card = if a=0 then 0 else 1 := by
  rw [reverse_linear]
  by_cases ha : a=0
  · simp [ha]
  · rw [if_neg ha]
    have he : (1-C a*X : ℝ[X]) = C (-a)*(X-C a⁻¹) := by
      rw [mul_sub,←C_mul]
      have h : -a*a⁻¹=-(1:ℝ) := by simp [ha]
      rw [h]
      simp
      ring
    rw [he,roots_C_mul _ (neg_ne_zero.mpr ha),roots_X_sub_C]
    simp

private theorem reverse_rootfree (P : ℝ[X]) (hp : P ≠ 0) (hroots : P.roots=0) :
    P.reverse.roots=0 := by
  classical
  apply Multiset.eq_zero_iff_forall_not_mem.mpr
  intro x hx
  have revne : P.reverse ≠ 0 := mt reverse_eq_zero.mp hp
  have hz := (mem_roots revne).mp hx
  have hx0 : x ≠ 0 := by
    intro he
    subst x
    have h := leadingCoeff_ne_zero.mpr hp
    apply h
    simpa only [IsRoot,←coeff_zero_eq_eval_zero,coeff_zero_reverse] using hz
  letI : Invertible (x⁻¹) := invertibleOfNonzero (inv_ne_zero hx0)
  have he := eval₂_reverse_eq_zero_iff (RingHom.id ℝ) (x⁻¹) P
  change P.reverse.eval (⅟(x⁻¹)) = 0 ↔ P.eval (x⁻¹) = 0 at he
  have root : P.IsRoot x⁻¹ := he.mp (by simpa only [invOf_eq_inv,inv_inv] using hz)
  have mem := (mem_roots hp).mpr root
  rw [hroots] at mem
  simp at mem

private theorem reverse_root_product_card (xs : Multiset ℝ) :
    ((xs.map fun a => (X-C a : ℝ[X])).prod.reverse).roots.card + xs.count 0 = xs.card := by
  classical
  induction xs using Multiset.induction_on with
  | empty => simp [Polynomial.reverse]
  | cons a xs ih =>
    have hn : (xs.map fun a => (X-C a : ℝ[X])).prod ≠ 0 :=
      (Polynomial.monic_multisetProd_X_sub_C xs).ne_zero
    simp only [Multiset.map_cons,Multiset.prod_cons,reverse_mul_of_domain]
    rw [roots_mul (mul_ne_zero (mt reverse_eq_zero.mp (X_sub_C_ne_zero a))
      (mt reverse_eq_zero.mp hn)),Multiset.card_add,reverse_linear_roots_card]
    by_cases ha : a=0 <;> simp [ha,Multiset.count_cons,eq_comm] <;> omega

/-- Inversion preserves every nonzero real root, with its multiplicity. -/
theorem reverse_card_roots (P : ℝ[X]) (hp : P ≠ 0) :
    P.reverse.roots.card + P.rootMultiplicity 0 = P.roots.card := by
  classical
  obtain ⟨R,hR,_,hroots⟩ := P.exists_prod_multiset_X_sub_C_mul
  have rn : R ≠ 0 := by intro h; apply hp; rw [←hR,h,mul_zero]
  have pn : (P.roots.map fun a => (X-C a : ℝ[X])).prod ≠ 0 :=
    (Polynomial.monic_multisetProd_X_sub_C P.roots).ne_zero
  have h : P.reverse = ((P.roots.map fun a => (X-C a : ℝ[X])).prod).reverse * R.reverse := by
    conv_lhs => rw [←hR]
    rw [reverse_mul_of_domain]
  rw [h,roots_mul (mul_ne_zero (mt reverse_eq_zero.mp pn) (mt reverse_eq_zero.mp rn)),
    reverse_rootfree R rn hroots,Multiset.add_zero,←Polynomial.count_roots]
  exact reverse_root_product_card P.roots

/-- Padding the reversal inserts exactly the missing roots at reciprocal zero. -/
theorem reflect_eq_reverse_mul_X (P : ℝ[X]) (m : ℕ) (hm : P.natDegree ≤ m) :
    reflect m P = P.reverse * X^(m-P.natDegree) := by
  have h := reflect_mul P (1 : ℝ[X]) (F:=P.natDegree) (G:=m-P.natDegree) le_rfl (by simp)
  simpa only [Nat.add_sub_of_le hm,mul_one,reflect_one,Polynomial.reverse] using h

/-- Projective conservation of real roots, including both exceptional directions. -/
theorem reflect_card_roots (P : ℝ[X]) (hp : P ≠ 0) (m : ℕ) (hm : P.natDegree ≤ m) :
    (reflect m P).roots.card + P.rootMultiplicity 0 = P.roots.card + (m-P.natDegree) := by
  rw [reflect_eq_reverse_mul_X P m hm,
    roots_mul (mul_ne_zero (mt reverse_eq_zero.mp hp) (pow_ne_zero _ X_ne_zero)),Multiset.card_add]
  have h := reverse_card_roots P hp
  simp only [roots_X_pow,Multiset.card_nsmul,Multiset.card_singleton,mul_one]
  omega

private theorem taylor_rootfree (P : ℝ[X]) (c : ℝ) (hp : P ≠ 0) (hroots : P.roots=0) :
    (taylor c P).roots=0 := by
  classical
  apply Multiset.eq_zero_iff_forall_not_mem.mpr
  intro x hx
  have hn : taylor c P ≠ 0 := by exact (Polynomial.comp_X_add_C_ne_zero_iff).mpr hp
  have h := (mem_roots hn).mp hx
  have mem : x+c ∈ P.roots := (mem_roots hp).mpr (by simpa only [IsRoot,taylor_eval] using h)
  rw [hroots] at mem
  simp at mem

private theorem taylor_root_product_card (xs : Multiset ℝ) (c : ℝ) :
    (taylor c ((xs.map fun a => (X-C a : ℝ[X])).prod)).roots.card = xs.card := by
  classical
  induction xs using Multiset.induction_on with
  | empty => simp
  | cons a xs ih =>
    have hn : (xs.map fun a => (X-C a : ℝ[X])).prod ≠ 0 :=
      (Polynomial.monic_multisetProd_X_sub_C xs).ne_zero
    have trans : taylor c (X-C a : ℝ[X]) = X-C (a-c) := by
      simp only [map_sub,taylor_X,taylor_C,map_sub]
      ring
    simp only [Multiset.map_cons,Multiset.prod_cons,taylor_mul,trans]
    rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (by exact (Polynomial.comp_X_add_C_ne_zero_iff).mpr hn)),Multiset.card_add,roots_X_sub_C,ih]
    simp [Nat.add_comm]

/-- Translation does not change the full real-root multiplicity count. -/
theorem taylor_card_roots (P : ℝ[X]) (hp : P ≠ 0) (c : ℝ) :
    (taylor c P).roots.card = P.roots.card := by
  obtain ⟨R,hR,_,hroots⟩ := P.exists_prod_multiset_X_sub_C_mul
  have rn : R ≠ 0 := by intro h; apply hp; rw [←hR,h,mul_zero]
  have pn : (P.roots.map fun a => (X-C a : ℝ[X])).prod ≠ 0 :=
    (Polynomial.monic_multisetProd_X_sub_C P.roots).ne_zero
  conv_lhs => rw [←hR,taylor_mul]
  rw [roots_mul (mul_ne_zero (by exact (Polynomial.comp_X_add_C_ne_zero_iff).mpr pn)
    (by exact (Polynomial.comp_X_add_C_ne_zero_iff).mpr rn)),
    taylor_rootfree R c rn hroots,Multiset.add_zero]
  exact taylor_root_product_card P.roots c

/-- Root conservation for the full coordinate x=c+1/u. -/
theorem translated_reflect_card_roots (P : ℝ[X]) (hp : P ≠ 0) (c : ℝ)
    (m : ℕ) (hm : P.natDegree ≤ m) :
    (reflect m (taylor c P)).roots.card + P.rootMultiplicity c =
      P.roots.card + (m-P.natDegree) := by
  have hn : taylor c P ≠ 0 := by exact (Polynomial.comp_X_add_C_ne_zero_iff).mpr hp
  have h := reflect_card_roots (taylor c P) hn m (by simpa only [natDegree_taylor] using hm)
  rw [natDegree_taylor,taylor_card_roots P hp c] at h
  rw [rootMultiplicity_eq_rootMultiplicity (p:=P) (t:=c)]
  exact h

end MixedLoewner.KernelMoment
