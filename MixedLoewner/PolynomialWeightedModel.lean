import MixedLoewner.PolynomialSymmetricModel
import MixedLoewner.PolynomialSymmetricSamples
import MixedLoewner.PolynomialSimpleRolle

/-! # The polynomial model for weighted Rolle

This proves Lemma 14.3 with the polynomial family in the paper. Choosing
symmetric distinct real parameters makes the critical derivative even.
Its positive coefficients, followed by multiplicity Rolle, verify exactly
the same simple real-zero counts without two-scale Rouché estimates.
-/
noncomputable section
open Polynomial Filter Set Finset
open scoped Topology BigOperators
namespace MixedLoewner.PolynomialModel
open KernelMoment

/-- A monic degree-(a+2r) polynomial with a real roots has derivatives with
exactly a-k real roots for k≤a; all of those roots are simple. -/
theorem exists_monic_prescribed_real_count (a r : ℕ) :
    ∃ P : ℝ[X], P.Monic ∧ P.natDegree=a+2*r ∧
      ∀ k≤a, ((derivative^[k]) P).roots.card=a-k ∧
        ((derivative^[k]) P).roots.Nodup ∧
        ∀ x : ℝ, ((derivative^[k]) P).eval x=0 →
          ((derivative^[k]) P).rootMultiplicity x=1 := by
  let ε := a%2
  let s := a/2
  have parity : ε+2*s=a := Nat.mod_add_div a 2
  have hε : ε≤1 := Nat.le_of_lt_succ (Nat.mod_lt a (by decide))
  obtain ⟨δ,hδ,nonneg,positive⟩ := exists_scaled_product_high_positive
    (squaredRootPolynomial_monic s) s r (squaredRootPolynomial_degree s)
  let P := symmetricModel ε s r δ
  obtain ⟨S,card,zeros⟩ := symmetricModel_samples ε s r δ hε hδ
  have carda : S.card=a := card.trans parity
  have top (x : ℝ) : ((derivative^[S.card]) P).eval x≠0 := by
    rw [card]
    exact (even_derivative_positive ε s _ nonneg positive x).ne'
  refine ⟨P,symmetricModel_monic ε s r δ,?_,fun k hk=>?_⟩
  · change (symmetricModel ε s r δ).natDegree=_
    rw [symmetricModel_degree]
    omega
  · simpa only [carda] using iterated_derivative_roots_simple_of_top_nonvanishing
      P S zeros top k (carda.symm ▸ hk)

/-- Lemma 14.3. Both real-zero counts are the exact weighted credits χ,
and every real zero of the polynomial and its k-th derivative is simple. -/
theorem polynomial_model (N k m : ℕ) (hN : 0<N) (hk : 0<k)
    (hkm : k<m) (hm : m≤k+2*N-1) :
    ∃ P : ℝ[X], P.Monic ∧ P.natDegree=m ∧
      (∀ x : ℝ, P.IsRoot x → P.rootMultiplicity x=1) ∧
      (P.roots.toFinset.card:ℤ)=min (m:ℤ) (2*((N+k:ℕ):ℤ)-m) ∧
      (∀ x : ℝ, ((derivative^[k]) P).IsRoot x →
        ((derivative^[k]) P).rootMultiplicity x=1) ∧
      (((derivative^[k]) P).roots.toFinset.card:ℤ)=min ((m-k:ℕ):ℤ) (2*(N:ℤ)-(m-k:ℕ)) := by
  let a := min m (2*(N+k)-m)
  let r := m-(N+k)
  have bound : m≤2*(N+k) := by omega
  have degree : a+2*r=m := by
    dsimp [a,r]
    omega
  have ka : k≤a := by dsimp [a]; omega
  obtain ⟨P,monic,deg,counts⟩ := exists_monic_prescribed_real_count a r
  obtain ⟨c0,n0,s0⟩ := counts 0 (Nat.zero_le _)
  obtain ⟨ck,nk,sk⟩ := counts k ka
  have real0 : P.roots.toFinset.card=a := by
    have hn : P.roots.Nodup := by simpa using n0
    rw [Multiset.toFinset_card_eq_card_iff_nodup.mpr hn]
    simpa using c0
  have realk : ((derivative^[k]) P).roots.toFinset.card=a-k := by
    rw [Multiset.toFinset_card_eq_card_iff_nodup.mpr nk,ck]
  refine ⟨P,monic,deg.trans degree,by simpa only [Function.iterate_zero,Function.id_def] using s0,?_,sk,?_⟩
  · rw [real0]
    dsimp [a]
    omega
  · rw [realk]
    dsimp [a]
    omega

end MixedLoewner.PolynomialModel
