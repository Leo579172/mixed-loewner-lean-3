import MixedLoewner.WronskianOperator
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! Coefficient uniqueness from a nonsingular scalar jet matrix. -/

noncomputable section
open Matrix Finset
open scoped BigOperators

namespace MixedLoewner.Analytic
open AngularSubresultant

theorem applyRow_reverse (n : ℕ) (p : Row) (v : ℝ → ℝ) (t : ℝ) :
    applyRow n p v t = p 0 t * iteratedDeriv n v t +
      ∑ i : Fin n, p (n-i.val) t * iteratedDeriv i.val v t := by
  let F (j : ℕ) := p j t * iteratedDeriv (n-j) v t
  have he : (∑ i ∈ range (n+1), p (n-i) t * iteratedDeriv i v t) =
      ∑ i ∈ range (n+1), F (n-i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hin : i ≤ n := by have := mem_range.mp hi; omega
    simp [F, Nat.sub_sub_self hin]
  have hr : (∑ i ∈ range (n+1), F (n-i)) = applyRow n p v t := by
    simpa [F, applyRow] using Finset.sum_range_reflect F (n+1)
  rw [← he.trans hr, Finset.sum_range_succ,
    Fin.sum_univ_eq_sum_range (fun i => p (n-i) t * iteratedDeriv i v t)]
  simp only [Nat.sub_self]
  ring

/-- A lower-order row vanishing on a nonsingular family of n-jets is zero.
The leading coefficient is explicitly zero, so no dimension premise hides
the differential order in the conclusion. -/
theorem row_zero_of_wronskian {n : ℕ} (f : Fin n → ℝ → ℝ) (p : Row) (t : ℝ)
    (hW : scalarWronskian f t ≠ 0) (hp0 : p 0 t = 0) (hpb : Bounded p n)
    (hpf : ∀ j, applyRow n p (f j) t = 0) : ∀ j, p j t = 0 := by
  let c (i : Fin n) := p (n-i.val) t
  have he : c ᵥ* scalarJetMatrix f t = 0 := by
    ext j
    change (∑ i : Fin n, p (n-i.val) t * iteratedDeriv i.val (f j) t) = 0
    have eq := applyRow_reverse n p (f j) t
    rw [hp0, zero_mul, zero_add] at eq
    exact eq.symm.trans (hpf j)
  have hc : c = 0 := Matrix.eq_zero_of_vecMul_eq_zero hW he
  intro j
  by_cases hj0 : j = 0
  · subst j
    exact hp0
  by_cases hj : j ≤ n
  · let i : Fin n := ⟨n-j, by omega⟩
    have hci := congrFun hc i
    simpa [c, i, Nat.sub_sub_self hj] using hci
  · rw [hpb j (by omega)]
    rfl

/-- A monic row annihilating the defining functions is the cofactor row.
This is the uniqueness used when identifying the reconstructed operator. -/
theorem row_eq_wronskianRow_at {n : ℕ} (f : Fin n → ℝ → ℝ) (p : Row) (t : ℝ)
    (hW : scalarWronskian f t ≠ 0) (hp0 : p 0 t = 1) (hpb : Bounded p n)
    (hpf : ∀ j, applyRow n p (f j) t = 0) :
    ∀ j, p j t = wronskianRow f j t := by
  have he := row_zero_of_wronskian f (p - wronskianRow f) t hW
    (by simp [hp0, wronskianRow_monic f t hW])
    (fun j hj => by simp [hpb j hj, wronskianRow_bounded f j hj])
    (fun j => by rw [applyRow_sub]; simp [hpf j, wronskianRow_annihilates f j])
  intro j
  exact sub_eq_zero.mp (he j)

end MixedLoewner.Analytic
