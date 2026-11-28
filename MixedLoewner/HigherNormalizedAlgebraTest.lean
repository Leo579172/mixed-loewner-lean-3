import MixedLoewner.HigherOrderSignedTest

/-! # A monic finite-algebra test in the unresolved orders

The two defining equations have leading monomials X^n and Y^n. The
finite-dimensional quotient and isolatedness of the physical zero follow
from those degree conditions.
-/
noncomputable section
open Complex MvPolynomial Set
open scoped ComplexConjugate
namespace MixedLoewner.HarmonicTail
open Analytic CartesianPolynomial

/-- Monic independent leading powers and lower total-degree remainders
suffice to make the two-generator complex quotient finite dimensional. -/
theorem finite_monic_pair_algebra (n : ℕ) (F G : Ring₂)
    (hF : F.totalDegree<n) (hG : G.totalDegree<n) :
    Module.Finite ℂ (Ring₂ ⧸ Ideal.span ({X 0^n+F,X 1^n+G} : Set Ring₂)) := by
  let J := Ideal.span ({X 0^n+F,X 1^n+G} : Set Ring₂)
  apply FiniteLeadingQuotient.finite_of_mixed_leading_powers J n 0 0 F G (by norm_num) hF hG
  · simpa only [map_zero,zero_mul,add_zero] using (Ideal.subset_span (Set.mem_insert _ _) : X 0^n+F∈J)
  · simpa only [map_zero,zero_mul,zero_add] using (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)) : X 1^n+G∈J)

/-- Only arbitrary-degree monic polynomial pairs with a normalized
operator of order at least three remain. Testing requires vanishing at
the origin, the two degree inequalities and an exact representation of
the field on the real slice. -/
def HigherNormalizedMonicAlgebraBound : Prop :=
  ∀ (P : Ring₂) (tail : List ℂ), 2≤tail.length → (∀ b∈tail, ‖b‖<1) →
    ∀ (n : ℕ) (F G : Ring₂), F.totalDegree<n → G.totalDegree<n →
    let bs := (0:ℂ)::tail
    let f := mixed bs (asComplex (polyPotential P))
    Represents (X 0^n+F) (X 1^n+G) f → f 0=0 →
    ∃ k : ℤ, HasLocalIndex f k ∧ -(bs.length:ℤ)≤k

theorem mixedIndexBound_iff_higherNormalizedMonicAlgebraBound :
    MixedIndexBound ↔ HigherNormalizedMonicAlgebraBound := by
  constructor
  · intro bound P tail _ hb n F G hf hg
    dsimp only
    intro rep at0
    apply (mixedIndexBound_iff_finiteAlgebraIndexBound.mp bound) P _ _ (0::tail) (by simp) (by simpa using hb)
      (finite_monic_pair_algebra n F G hf hg) rep at0
  · intro test
    apply mixed_iff_zeroFirst.mpr
    intro U tail hU hb hi
    let bs := (0:ℂ)::tail
    by_cases small : bs.length≤2
    · exact mixed_bound_of_length_le_two hU (by simp [bs]) small (by simpa [bs] using hb) hi
    have high : 2≤tail.length := by
      simp only [bs,List.length_cons] at small
      omega
    obtain ⟨ts,K,_,output,tails⟩ := exists_index_preserving_harmonic_tail hU bs hi
    let n := K+1
    have hn : K<n := Nat.lt_succ_self _
    have degree := output.trans_lt hn
    obtain ⟨iso,same⟩ := tails n hn
    obtain ⟨P,hP⟩ := harmonicTail_is_polyPotential ts bs n
    have rep : Represents (X 0^n+tailRemainder ts bs n id) (X 1^n+tailRemainder ts bs n conj)
        (mixed bs (asComplex (harmonicTailInput ts bs n))) := by
      refine ⟨leadingScale n bs.length,div_ne_zero (by exact_mod_cast (derivMult_pos n bs.length).ne') (by norm_num),?_⟩
      intro z
      simpa [fieldEquation,conjugateEquation,bs] using tailEquations_eval ts bs n z
    rw [←hP] at rep iso
    obtain ⟨k,hk,lb⟩ := test P tail high hb n _ _ (tailRemainder_degree ts bs n id degree)
      (tailRemainder_degree ts bs n conj degree) rep iso.1
    rw [hP] at hk
    exact ⟨k,(same k).mpr hk,lb⟩

end MixedLoewner.HarmonicTail
