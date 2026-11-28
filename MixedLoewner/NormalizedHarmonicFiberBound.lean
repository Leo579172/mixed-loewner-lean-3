import MixedLoewner.NormalizedHarmonicFibers

/-! A normalized harmonic tail of top degree n has at most n² points in
every fiber. The bound follows from the rectangular spanning set of its
two-variable coordinate algebra. -/
noncomputable section
open Complex MvPolynomial Set
open scoped ComplexConjugate
namespace MixedLoewner.HarmonicTail
open Analytic CartesianPolynomial

/-- Arbitrary, independent complex constants can be prescribed in the two
equations. Their quotient ring is finite dimensional in every fiber. -/
theorem finrank_normalized_tail_fiber_algebra (ts : List (ℝ×ℕ×ℕ)) (tail : List ℂ) (n : ℕ)
    (degree : ceiling (mixedTerms (0::tail) (lift ts))<n) (u v : ℂ) :
    let bs := (0:ℂ)::tail
    Module.finrank ℂ (Ring₂ ⧸ Ideal.span ({fieldEquation ts bs n-C u,conjugateEquation ts bs n-C v} : Set Ring₂)) ≤ n^2 := by
  let bs := (0:ℂ)::tail
  let f := tailRemainder ts bs n id-C u
  let g := tailRemainder ts bs n conj-C v
  have degr (c : ℂ→ℂ) (x : ℂ) : (tailRemainder ts bs n c-C x).totalDegree<n := by
    apply lt_of_le_of_lt (totalDegree_sub _ _) (max_lt ?_ ?_)
    · exact tailRemainder_degree ts bs n c degree
    · simpa only [totalDegree_C] using Nat.zero_lt_of_lt degree
  let J := Ideal.span ({fieldEquation ts bs n-C u,conjugateEquation ts bs n-C v} : Set Ring₂)
  change Module.finrank ℂ (Ring₂ ⧸ J) ≤ n^2
  refine (FiniteLeadingQuotient.finite_and_finrank_le_of_mixed_leading_powers J n 0 0 f g (by norm_num) (degr id u) (degr conj v) ?_ ?_).2
  · have h : fieldEquation ts bs n-C u ∈ J := Ideal.subset_span (Set.mem_insert _ _)
    simpa [fieldEquation,bs,f,add_sub_assoc] using h
  · have h : conjugateEquation ts bs n-C v ∈ J := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    simpa [conjugateEquation,bs,g,add_sub_assoc] using h

theorem ncard_normalized_tail_fiber_le (ts : List (ℝ×ℕ×ℕ)) (tail : List ℂ) (n : ℕ)
    (degree : ceiling (mixedTerms (0::tail) (lift ts))<n) (v : ℂ) :
    let bs := (0:ℂ)::tail
    {z : ℂ | mixed bs (asComplex (harmonicTailInput ts bs n)) z=v}.ncard ≤ n^2 := by
  let bs := (0:ℂ)::tail
  let A := leadingScale n bs.length
  have hA : A≠0 := div_ne_zero (by exact_mod_cast (derivMult_pos n bs.length).ne') (by norm_num)
  let P := fieldEquation ts bs n-C (v/A)
  let Q := conjugateEquation ts bs n-C (conj v/A)
  have fin := finite_normalized_tail_fiber_algebra ts tail n degree (v/A) (conj v/A)
  have ⟨finiteZ,hc⟩ := FiniteLeadingQuotient.finite_and_card_le_finrank_of_finite_quotient P Q fin
  have bound := hc.trans (finrank_normalized_tail_fiber_algebra ts tail n degree (v/A) (conj v/A))
  have inj : Function.Injective realSlice := fun x y h => congrFun h 0
  refine (Set.ncard_le_ncard_of_injOn realSlice ?_ inj.injOn finiteZ).trans bound
  intro z hz
  change mixed bs (asComplex (harmonicTailInput ts bs n)) z=v at hz
  obtain ⟨ef,eg⟩ := tailEquations_eval ts bs n z
  rw [hz] at ef eg
  change eval (realSlice z) P=0 ∧ eval (realSlice z) Q=0
  simp only [P,Q,map_sub,eval_C,sub_eq_zero]
  constructor
  · apply (eq_div_iff hA).mpr
    simpa only [mul_comm] using ef
  · apply (eq_div_iff hA).mpr
    simpa only [mul_comm] using eg

end MixedLoewner.HarmonicTail
