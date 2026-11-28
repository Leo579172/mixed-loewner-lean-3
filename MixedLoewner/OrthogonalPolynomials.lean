import MixedLoewner.Moments
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# Existence and uniqueness of monic orthogonal characteristic polynomials

Project `X^k` onto the finite-dimensional space of lower-degree polynomials
using the positive weighted evaluation form.  The difference is monic of
degree `k`.  The same positivity forces uniqueness.
-/

open Polynomial
open scoped BigOperators Polynomial

namespace MixedLoewner.Moments

variable {ι : Type*} [Fintype ι]

private theorem pair_comm (nodes weight : ι → ℝ) (p q : ℝ[X]) :
    weightedPair nodes weight p q = weightedPair nodes weight q p := by
  unfold weightedPair
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (p.eval _) (q.eval _)]

private theorem pair_add (nodes weight : ι → ℝ) (p q t : ℝ[X]) :
    weightedPair nodes weight p (q+t) =
      weightedPair nodes weight p q + weightedPair nodes weight p t := by
  simp only [weightedPair, eval_add, mul_add, Finset.sum_add_distrib]

private theorem pair_smul (nodes weight : ι → ℝ) (p q : ℝ[X]) (a : ℝ) :
    weightedPair nodes weight p (a • q) = a * weightedPair nodes weight p q := by
  unfold weightedPair
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_smul, smul_eq_mul]
  ac_rfl

private noncomputable def lowerTest (nodes weight : ι → ℝ) (p : ℝ[X]) (k : ℕ) :
    Module.Dual ℝ (degreeLT ℝ k) where
  toFun q := weightedPair nodes weight p q
  map_add' a b := pair_add nodes weight p a b
  map_smul' a b := pair_smul nodes weight p b a

private noncomputable def lowerForm (nodes weight : ι → ℝ) (k : ℕ) :
    LinearMap.BilinForm ℝ (degreeLT ℝ k) where
  toFun p := lowerTest nodes weight p k
  map_add' p q := by
    ext t
    change weightedPair nodes weight ((p : ℝ[X]) + q) t = _ + _
    rw [pair_comm, pair_add, pair_comm nodes weight (t : ℝ[X]) p,
      pair_comm nodes weight (t : ℝ[X]) q]
    rfl
  map_smul' a p := by
    ext t
    change weightedPair nodes weight (a • (p : ℝ[X])) t = a * _
    rw [pair_comm, pair_smul, pair_comm nodes weight (t : ℝ[X]) p]
    rfl

private theorem lowerForm_nondegenerate (nodes weight : ι → ℝ)
    (distinct : Function.Injective nodes) (positive : ∀ i, 0 < weight i)
    (k : ℕ) (dimBound : k ≤ Fintype.card ι) :
    (lowerForm nodes weight k).Nondegenerate := by
  intro p h
  apply Subtype.ext
  change (p : ℝ[X]) = 0
  by_contra hp
  have small : (p : ℝ[X]).natDegree < k :=
    (natDegree_lt_iff_degree_lt hp).mpr (mem_degreeLT.mp p.property)
  have hh := squared_norm_pos nodes weight distinct positive p hp (small.trans_le dimBound)
  exact (ne_of_gt hh) (h p)

/-- The index `k` may even equal the node count for existence/uniqueness;
strict positivity of the resulting norm requires the strict degree bound. -/
theorem exists_monic_orthogonal (nodes weight : ι → ℝ) (distinct : Function.Injective nodes)
    (positive : ∀ i, 0 < weight i) (k : ℕ) (dimBound : k ≤ Fintype.card ι) :
    ∃ p : ℝ[X], p.Monic ∧ p.natDegree = k ∧ OrthogonalBelow nodes weight p := by
  letI : FiniteDimensional ℝ (degreeLT ℝ k) := (degreeLTEquiv ℝ k).symm.finiteDimensional
  let B := lowerForm nodes weight k
  have hB : B.Nondegenerate := lowerForm_nondegenerate nodes weight distinct positive k dimBound
  let f := lowerTest nodes weight (X^k) k
  let proj : degreeLT ℝ k := (B.toDual hB).symm f
  have hlow : (proj : ℝ[X]).degree < k := mem_degreeLT.mp proj.property
  have hdeg : (X^k - (proj : ℝ[X])).degree = (k : WithBot ℕ) := by
    rw [degree_sub_eq_left_of_degree_lt, degree_X_pow]
    simpa only [degree_X_pow] using hlow
  refine ⟨X^k - (proj : ℝ[X]), monic_X_pow_sub hlow, natDegree_eq_of_degree_eq_some hdeg, ?_⟩
  intro t ht
  rw [hdeg] at ht
  let t' : degreeLT ℝ k := ⟨t, mem_degreeLT.mpr ht⟩
  have heq : weightedPair nodes weight proj t = weightedPair nodes weight (X^k) t :=
    LinearMap.BilinForm.apply_toDual_symm_apply (B := B) (hB := hB) f t'
  rw [pair_comm, weightedPair_sub_right, pair_comm nodes weight t (proj : ℝ[X]),
    pair_comm nodes weight t (X ^ k), heq, sub_self]

theorem existsUnique_monic_orthogonal (nodes weight : ι → ℝ)
    (distinct : Function.Injective nodes) (positive : ∀ i, 0 < weight i)
    (k : ℕ) (dimBound : k ≤ Fintype.card ι) :
    ∃! p : ℝ[X], p.Monic ∧ p.natDegree = k ∧ OrthogonalBelow nodes weight p := by
  obtain ⟨p, hm, hd, ho⟩ := exists_monic_orthogonal nodes weight distinct positive k dimBound
  refine ⟨p, ⟨hm, hd, ho⟩, ?_⟩
  rintro q ⟨qm, qd, qo⟩
  have degEq : q.degree = p.degree := by
    rw [degree_eq_natDegree qm.ne_zero, degree_eq_natDegree hm.ne_zero, qd, hd]
  have small := degree_sub_lt degEq qm.ne_zero (qm.leadingCoeff.trans hm.leadingCoeff.symm)
  have hp := ho (q - p) (lt_of_lt_of_eq small degEq)
  have hq := qo (q - p) small
  apply sub_eq_zero.mp
  by_contra hnon
  have smallNat : (q-p).natDegree < k := by
    apply (natDegree_lt_iff_degree_lt hnon).mpr
    simpa only [degree_eq_natDegree qm.ne_zero, qd] using small
  have hh := squared_norm_pos nodes weight distinct positive (q-p) hnon (smallNat.trans_le dimBound)
  apply (ne_of_gt hh)
  rw [weightedPair_sub_right, pair_comm nodes weight (q-p) q, pair_comm nodes weight (q-p) p,
    hp, hq, sub_self]

end MixedLoewner.Moments
