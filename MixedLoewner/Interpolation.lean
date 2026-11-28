import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

/-!
# The constant mixed characteristic matrix

Inputs of rank `r` use the top `d-r` Lagrange moments and `r` positively
weighted power moments. We prove that these rows have trivial common kernel
for arbitrary distinct real nodes and strictly positive weights. The first
block is normalized using the barycentric weight: Mathlib identifies it with
the inverse derivative of the nodal polynomial at the node.
-/
namespace MixedLoewner.Interpolation
open Polynomial
open scoped BigOperators

noncomputable section

/-- The inverse derivative of the nodal polynomial at the i-th node. -/
def barycentric {d : ℕ} (v : Fin d → ℝ) (i : Fin d) : ℝ :=
  Lagrange.nodalWeight Finset.univ v i

theorem barycentric_eq_inverse_derivative {d : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    barycentric v i =
       ((Polynomial.derivative (Lagrange.nodal Finset.univ v)).eval (v i))⁻¹ :=
  Lagrange.nodalWeight_eq_eval_nodal_derative (Finset.mem_univ i)

/-- Highest possible coefficient of a degree less than `d` interpolant. -/
theorem topCoefficient {d : ℕ} (v : Fin d → ℝ) (hv : Function.Injective v)
    (f : ℝ[X]) (hf : f.degree < (d : WithBot ℕ)) :
    f.coeff (d-1) = ∑ i, f.eval (v i) * barycentric v i := by
  classical
  let s : Finset (Fin d) := Finset.univ
  have hs : s.card = d := by simp [s]
  have hvs : Set.InjOn v s := hv.injOn
  have H := Lagrange.eq_interpolate hvs (f := f) (by rwa [hs])
  have hb (i : Fin d) : (Lagrange.basis s v i).coeff (d-1) = barycentric v i := by
    have hi : i ∈ s := Finset.mem_univ _
    let q := Lagrange.nodal (s.erase i) v
    have hq : q.natDegree = d-1 := by
      simp [q, Lagrange.natDegree_nodal, Finset.card_erase_of_mem hi, hs]
    have hmonic : q.Monic := Lagrange.nodal_monic
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi,
        ← Lagrange.nodal_erase_eq_nodal_div hi, Polynomial.coeff_C_mul]
    change Lagrange.nodalWeight s v i * q.coeff (d-1) = barycentric v i
    rw [← hq, hmonic.coeff_natDegree, mul_one]
    rfl
  calc
    f.coeff (d-1) = (Lagrange.interpolate s v (fun i => f.eval (v i))).coeff (d-1) :=
       congrArg (fun g : ℝ[X] => g.coeff (d-1)) H
    _ = _ := by
      simp only [Lagrange.interpolate_apply, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, hb]
      rfl

/-- A single carefully chosen input moment excludes any nonzero interpolant
of degree at least `r`. This is equivalent to successive degree reduction. -/
theorem degreeDrop {d r : ℕ} (v : Fin d → ℝ) (hv : Function.Injective v)
    (f : ℝ[X]) (hf : f ≠ 0) (hdeg : f.natDegree < d)
    (hrows : ∀ l, l < d-r → ∑ i, f.eval (v i) * v i ^ l * barycentric v i = 0) :
    f.natDegree < r := by
  by_contra hr
  let l := d-1-f.natDegree
  have htop : f.natDegree+l = d-1 := by dsimp [l]; omega
  have hl : l < d-r := by dsimp [l]; omega
  have hprod : f * X^l ≠ 0 := mul_ne_zero hf (pow_ne_zero _ X_ne_zero)
  have hdeg' : (f * X^l).degree < (d : WithBot ℕ) := by
    apply (Polynomial.natDegree_lt_iff_degree_lt hprod).mp
    rw [Polynomial.natDegree_mul_X_pow _ hf, htop]
    omega
  have H := topCoefficient v hv (f*X^l) hdeg'
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at H
  rw [hrows l hl, ← htop, Polynomial.coeff_mul_X_pow, Polynomial.coeff_natDegree] at H
  exact (Polynomial.leadingCoeff_ne_zero.mpr hf) H

/-- Extending the output rows from monomials to any polynomial of degree
less than `r` by interchanging the two *finite* sums. -/
theorem outputPolynomial {d r : ℕ} (v weights u : Fin d → ℝ) (f : ℝ[X])
    (hf : f.natDegree < r) (hrows : ∀ a, a < r → ∑ i, weights i * u i * v i^a = 0) :
    ∑ i, weights i * u i * f.eval (v i) = 0 := by
  calc
    _ = ∑ a ∈ Finset.range r, f.coeff a * (∑ i, weights i * u i * v i^a) := by
      simp_rw [Polynomial.eval_eq_sum_range' hf, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro i _
      ac_rfl
    _ = 0 := Finset.sum_eq_zero fun a ha => by rw [hrows a (Finset.mem_range.mp ha), mul_zero]

/-- Nonsingularity at the level of its defining row equations. Both blocks
have explicit numerical entries, with no interpolation or positivity
conclusions supplied as hypotheses. -/
theorem mixedRowsKernel {d r : ℕ} (v weights u : Fin d → ℝ)
    (hv : Function.Injective v) (hw : ∀ i, 0 < weights i)
    (hinput : ∀ l, l < d-r → ∑ i, u i * v i^l * barycentric v i = 0)
    (houtput : ∀ a, a < r → ∑ i, weights i * u i * v i^a = 0) :
    ∀ i, u i = 0 := by
  classical
  let f := Lagrange.interpolate Finset.univ v u
  have hval (i : Fin d) : f.eval (v i) = u i :=
    Lagrange.eval_interpolate_at_node u hv.injOn (Finset.mem_univ i)
  by_cases h0 : f = 0
  · intro i
    simpa [h0] using (hval i).symm
  have hdeg : f.natDegree < d := by
    apply (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
    simpa [f] using Lagrange.degree_interpolate_lt u hv.injOn (s := Finset.univ)
  have hsmall := degreeDrop v hv f h0 hdeg (by simpa only [hval] using hinput)
  have hsq := outputPolynomial v weights u f hsmall houtput
  simp only [hval, mul_assoc] at hsq
  have hnon (i : Fin d) (_ : i ∈ Finset.univ) :
      0 ≤ weights i * (u i * u i) := mul_nonneg (hw i).le (mul_self_nonneg _)
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hnon).mp hsq i (Finset.mem_univ i)
  have hu := (mul_eq_zero.mp hi).resolve_left (ne_of_gt (hw i))
  exact (mul_eq_zero.mp hu).elim id id

/-- The numerical matrix in (M1). Its first block has `d-r` rows. -/
def characteristicMatrix {d : ℕ} (v weights : Fin d → ℝ) (r : ℕ) :
    Matrix (Fin d) (Fin d) ℝ := fun i j =>
  if i.val < d-r then v j ^ i.val * barycentric v j
  else weights j * v j ^ (i.val-(d-r))

/-- Invertibility of the actual square real characteristic matrix. -/
theorem characteristicMatrix_isUnit {d r : ℕ} (hr : r ≤ d) (v weights : Fin d → ℝ)
    (hv : Function.Injective v) (hw : ∀ i, 0 < weights i) :
    IsUnit (characteristicMatrix v weights r) := by
  classical
  let M := characteristicMatrix v weights r
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u₁ u₂ heq
  have hzero : M.mulVec (u₁-u₂) = 0 := by
    rw [Matrix.mulVec_sub, heq, sub_self]
  have hall : ∀ i, (u₁-u₂) i = 0 := by
    apply mixedRowsKernel (r := r) v weights (u₁-u₂) hv hw
    · intro l hl
      let i : Fin d := ⟨l, by omega⟩
      have he := congrFun hzero i
      change (∑ j, characteristicMatrix v weights r i j * (u₁-u₂) j) = 0 at he
      simpa only [characteristicMatrix, i, hl, if_true, mul_comm, mul_left_comm, mul_assoc] using he
    · intro a ha
      let i : Fin d := ⟨d-r+a, by omega⟩
      have he := congrFun hzero i
      change (∑ j, characteristicMatrix v weights r i j * (u₁-u₂) j) = 0 at he
      have hn : ¬d-r+a < d-r := by omega
      have hx : d-r+a-(d-r) = a := by omega
      simpa only [characteristicMatrix, i, hn, if_false, hx, mul_comm, mul_left_comm, mul_assoc]
        using he
  funext i
  exact sub_eq_zero.mp (hall i)

end
end MixedLoewner.Interpolation
