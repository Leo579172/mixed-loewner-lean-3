import MixedLoewner.FirstWeightComparison

/-! # The first comparison closes at a split into single odd real arcs -/
noncomputable section
open Complex Filter Polynomial Finset
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open PolynomialSites Characteristic

/-- Once each limiting slope has at most one sign-changing arc, a genuine
primitive costs at most one even if the projection has arbitrary extra even
multiplicities. The bound uses the signs at the actual real sheets. -/
theorem primitive_at_separated_slopes (D : MeasuredChart) (Y : ℂ → ℝ) {t : ℝ}
    (hu : D.P.system.UnitCharges (D.P.system.sliceWeight t (D.field Y t)))
    (simple : ∀ a : ℝ, (D.P.system.oddPacket (nextCenter D.bc D.p (a:ℂ)) (D.p+1)).card≤1)
    (G : ℝ[X]) (identity : D.measure Y t =
      1+∑ a ∈ G.roots.toFinset,(D.P.childMeasure D.b D.p Y t a-1)) :
    D.measure Y t ≤ 1 := by
  rw [identity]
  have hsum : (∑ a ∈ G.roots.toFinset,(D.P.childMeasure D.b D.p Y t a-1)) ≤ 0 := by
    refine Finset.sum_nonpos fun a _ => ?_
    let C := D.P.system.measuredPacket hu (nextCenter D.bc D.p (a:ℂ)) (D.p+1) true
    have hm : D.P.childMeasure D.b D.p Y t a ≤ ((D.P.system.oddPacket (nextCenter D.bc D.p (a:ℂ)) (D.p+1)).card:ℤ) :=
      C.sizeBound
    have hh := simple a
    omega
  omega

/-- In particular this closes the primitive branch of a genuine split of
two odd arcs. The comparison degree and witness of the strict/tied branches
are computed by the earlier physical estimates. -/
theorem first_alternative_at_single_children (D : MeasuredChart) (assigned : SignedInduction.Assigned)
    {L : ℕ} (hL : 0<L) {w : Bool} (Y : ℂ → ℝ)
    (simple : ∀ a : ℝ, (D.P.system.oddPacket (nextCenter D.bc D.p (a:ℂ)) (D.p+1)).card≤1)
    (first : ∀ᶠ t : ℝ in 𝓝[>] 0, D.FirstAlternative assigned L w Y t) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ h, SignedInduction.Split assigned (D.packet t Y h) L w := by
  filter_upwards [D.unit_charges Y,first] with t hu h
  rcases h with h|⟨G,_,_,_,eqn⟩
  · exact h
  · have hcap := D.primitive_at_separated_slopes Y hu simple G eqn
    refine ⟨hu,SignedInduction.Split.measured L w le_rfl (fun _ => rfl) ?_ ?_⟩
    · change D.measure Y t ≤ (L:ℤ)+1
      omega
    · change D.measure Y t=(L:ℤ)+1 → _
      omega

/-- A true separation of at most two odd arcs has singleton or empty children
at every limiting slope. This is the two-arc stopping case at every rank. -/
theorem first_alternative_at_two_arc_split (D : MeasuredChart) (assigned : SignedInduction.Assigned)
    {L : ℕ} (hL : 0<L) {w : Bool} (Y : ℂ → ℝ)
    (small : (D.P.system.oddPacket D.bc D.p).card≤2)
    (split : FiniteContacts.Splits D.P.system.coefficients (D.P.system.oddPacket D.bc D.p) D.p)
    (first : ∀ᶠ t : ℝ in 𝓝[>] 0, D.FirstAlternative assigned L w Y t) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ h, SignedInduction.Split assigned (D.packet t Y h) L w := by
  apply D.first_alternative_at_single_children assigned hL Y _ first
  intro a
  rw [D.P.system.odd_child]
  have h : ((D.P.system.oddPacket D.bc D.p).filter (fun i => D.P.system.coefficients i D.p=(a:ℂ))).card <
      (D.P.system.oddPacket D.bc D.p).card := by
    apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩)
    intro h
    obtain ⟨i,hi,j,hj,hne⟩ := split
    rw [←h] at hi hj
    exact hne ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  omega

end MixedLoewner.PuiseuxSheets.MeasuredChart
