import MixedLoewner.PositiveOrderTwo

/-! # The all-order manuscript statement in both Wirtinger conventions

The integer is the winding on every sufficiently small counterclockwise
circle. Reversing the Wirtinger convention on a real input conjugates the
field with conjugated coefficients, which changes the sign of its index.
-/
noncomputable section
open Complex
open scoped ComplexConjugate
namespace MixedLoewner.Analytic

/-- Theorem (T), with its order and every hypothesis explicit. -/
theorem mixed_index_lower_of_general (h : MixedIndexBound) (d : ℕ) (hd : 1≤d)
    (U : ℂ→ℝ) (bs : List ℂ) (degree : bs.length=d) (hU : AnalyticAt ℝ U 0)
    (inside : ∀ b ∈ bs, ‖b‖<1) (isolated : IsolatedZero (mixed bs (asComplex U))) :
    ∃! i : ℤ, HasLocalIndex (mixed bs (asComplex U)) i ∧ -(d : ℤ) ≤ i := by
  have nonempty : bs≠[] := fun hn => by simp [hn] at degree; omega
  obtain ⟨i,idx,bound⟩ := h U bs hU nonempty inside isolated
  exact ⟨i,⟨idx,degree ▸ bound⟩,fun _ hi => localIndex_unique hi.1 idx⟩

/-- For products of conjugate-convention factors the same coefficient disk
gives the upper estimate. Coefficients are conjugated when passing to (T). -/
theorem mixed_index_upper_of_general (h : MixedIndexBound) (d : ℕ) (hd : 1≤d)
    (U : ℂ→ℝ) (bs : List ℂ) (degree : bs.length=d) (hU : AnalyticAt ℝ U 0)
    (inside : ∀ b ∈ bs, ‖b‖<1) (isolated : IsolatedZero (positiveMixed bs (asComplex U))) :
    ∃! i : ℤ, HasLocalIndex (positiveMixed bs (asComplex U)) i ∧ i ≤ (d : ℤ) := by
  rw [positiveMixed_of_real] at isolated ⊢
  obtain ⟨i,⟨idx,bound⟩,_⟩ := mixed_index_lower_of_general h d hd U (bs.map (conj:ℂ→ℂ))
    (by simpa using degree) hU (by
      intro b hb
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
      simpa using inside a ha) (isolated_conj isolated)
  have inv := localIndex_conj idx
  exact ⟨-i,⟨inv,by omega⟩,fun _ hi => localIndex_unique hi.1 inv⟩

end MixedLoewner.Analytic
