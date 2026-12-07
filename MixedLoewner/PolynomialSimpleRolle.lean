import MixedLoewner.PolynomialMultiplicityRolle
import Mathlib.Algebra.Polynomial.BigOperators

/-! # Distinct and simple zeros in the polynomial model

Iteration of interval Rolle produces the lower bound on distinct zeros.
The multiplicity version gives a matching upper bound when a later
polynomial derivative has no real zeros. Together these force simplicity.
-/
noncomputable section
open Set Polynomial Finset
open scoped BigOperators
namespace MixedLoewner.KernelMoment

/-- Every differentiation removes at most one from a prescribed finite
set of distinct real zeros. The new sample is produced by interval Rolle. -/
theorem iterated_derivative_distinct_samples (P : ℝ[X]) (S : Finset ℝ)
    (zeros : ∀ x∈S, P.eval x=0) (k : ℕ) (hk : k≤S.card) :
    ∃ T : Finset ℝ, T.card=S.card-k ∧
      ∀ x∈T, ((derivative^[k]) P).eval x=0 := by
  induction k generalizing P S with
  | zero => exact ⟨S,by simp,by simpa using zeros⟩
  | succ k ih =>
    have nonempty : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨Q,card,_,hz⟩ := polynomial_gap_roots P S nonempty zeros
    obtain ⟨T,hT,ht⟩ := ih P.derivative Q (fun x hx=>(hz x hx).1) (by omega)
    refine ⟨T,by omega,?_⟩
    simpa only [Function.iterate_succ_apply] using ht

/-- The multiplicity root count drops by at most one per derivative. -/
theorem card_roots_le_iterated_derivative_add (P : ℝ[X]) (k : ℕ) :
    P.roots.card≤((derivative^[k]) P).roots.card+k := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    have one := card_roots_le_derivative_card_roots_add_one P
    have rest := ih P.derivative
    rw [←Function.iterate_succ_apply] at rest
    simp only [Nat.succ_eq_add_one] at *
    omega

/-- A nonvanishing later derivative controls all earlier real roots,
including their multiplicities. -/
theorem iterated_derivative_roots_simple_of_top_nonvanishing
    (P : ℝ[X]) (S : Finset ℝ) (zeros : ∀ x∈S, P.eval x=0)
    (top : ∀ x : ℝ, ((derivative^[S.card]) P).eval x≠0)
    (k : ℕ) (hk : k≤S.card) :
    ((derivative^[k]) P).roots.card=S.card-k ∧
    ((derivative^[k]) P).roots.Nodup ∧
    ∀ x : ℝ, ((derivative^[k]) P).eval x=0 →
      ((derivative^[k]) P).rootMultiplicity x=1 := by
  classical
  let Q := (derivative^[k]) P
  have topne : (derivative^[S.card]) P≠0 := by
    intro hz; exact top 0 (by simp [hz])
  have qne : Q≠0 := by
    intro hz
    apply topne
    rw [show S.card=(S.card-k)+k by omega,Function.iterate_add_apply]
    change (derivative^[S.card-k]) Q=0
    rw [hz]
    exact iterate_derivative_zero
  have topcount : ((derivative^[S.card]) P).roots.card=0 := by
    apply Multiset.card_eq_zero.mpr
    apply Multiset.eq_zero_iff_forall_not_mem.mpr
    intro x hx
    exact top x ((mem_roots topne).mp hx)
  have upper := card_roots_le_iterated_derivative_add Q (S.card-k)
  have add : (derivative^[S.card-k]) Q=(derivative^[S.card]) P := by
    dsimp [Q]
    rw [←Function.iterate_add_apply, Nat.sub_add_cancel hk]
  rw [add,topcount,zero_add] at upper
  obtain ⟨T,hT,hz⟩ := iterated_derivative_distinct_samples P S zeros k hk
  have subset : T⊆Q.roots.toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((mem_roots qne).mpr (hz x hx))
  have lower := (card_le_card subset).trans (Multiset.toFinset_card_le (m:=Q.roots))
  have count : Q.roots.card=S.card-k := by omega
  have distinct : Q.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (by
    have bound := card_le_card subset
    have le := Multiset.toFinset_card_le (m:=Q.roots)
    omega)
  refine ⟨count,distinct,fun x hx=>?_⟩
  rw [←Polynomial.count_roots]
  exact Multiset.nodup_iff_count_eq_one.mp distinct x ((mem_roots qne).mpr hx)

/-- At the degree, a monic polynomial has the nonzero constant derivative m!. -/
theorem monic_top_derivative_nonvanishing (P : ℝ[X]) (monic : P.Monic)
    (x : ℝ) : ((derivative^[P.natDegree]) P).eval x≠0 := by
  have degree : ((derivative^[P.natDegree]) P).natDegree=0 :=
    Nat.eq_zero_of_le_zero (by simpa using natDegree_iterate_derivative P P.natDegree)
  rw [eq_C_of_natDegree_eq_zero degree,eval_C,coeff_iterate_derivative]
  simp [Nat.descFactorial_self,coeff_natDegree,monic.leadingCoeff,nsmul_eq_mul,Nat.factorial_ne_zero]

/-- A concrete monic polynomial of any degree whose roots, and the roots
of every derivative up to its degree, are real and simple. This is the
first case of the polynomial model in Lemma 14.3. -/
theorem exists_monic_real_simple_derivatives (m : ℕ) :
    ∃ P : ℝ[X], P.Monic ∧ P.natDegree=m ∧
      ∀ k≤m, ((derivative^[k]) P).roots.card=m-k ∧
        ((derivative^[k]) P).roots.Nodup ∧
        ∀ x : ℝ, ((derivative^[k]) P).eval x=0 →
          ((derivative^[k]) P).rootMultiplicity x=1 := by
  classical
  let S : Finset ℝ := (Finset.range m).image (fun j : ℕ => (j:ℝ))
  have card : S.card=m := by
    rw [Finset.card_image_of_injective _ (Nat.cast_injective : Function.Injective (fun j : ℕ => (j:ℝ)))]
    exact Finset.card_range m
  let P : ℝ[X] := ∏ x∈S, (X-C x)
  have monic : P.Monic := monic_prod_X_sub_C id S
  have degree : P.natDegree=m := by simpa only [P,natDegree_finset_prod_X_sub_C_eq_card] using card
  have roots : P.roots=S.val := roots_prod_X_sub_C S
  have zeros (x : ℝ) (hx : x∈S) : P.eval x=0 := by
    apply (mem_roots monic.ne_zero).mp
    rw [roots]
    exact hx
  refine ⟨P,monic,degree,fun k hk=>?_⟩
  have top (x : ℝ) : ((derivative^[S.card]) P).eval x≠0 := by
    rw [card,←degree]
    exact monic_top_derivative_nonvanishing P monic x
  simpa only [card] using iterated_derivative_roots_simple_of_top_nonvanishing P S zeros top k (card.symm ▸ hk)

end MixedLoewner.KernelMoment
