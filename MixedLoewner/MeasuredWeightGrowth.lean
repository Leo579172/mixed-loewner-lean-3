import MixedLoewner.ManuscriptTerminalTransfer

/-! # Projection weight on the descendants of a terminal site -/
noncomputable section
open Complex Finset
namespace MixedLoewner.PuiseuxSheets

theorem MeasuredChart.weight_le_child (D : MeasuredChart) (a : ℝ) : D.K≤(D.child a).K := by
  unfold MeasuredChart.K System.chartWeight
  apply Finset.sum_le_sum
  intro i _
  let u := D.P.system.coefficients i
  change contact u D.bc D.p ≤ contact u (D.child a).bc (D.p+1)
  by_contra! bad
  let j := contact u (D.child a).bc (D.p+1)
  have hj : j<D.p := bad.trans_le (contact_le ..)
  have diff := differ_at_contact (show j<D.p+1 by omega)
  have common : (D.child a).bc j = D.bc j := by
    change ((nextCenter D.b D.p a j:ℝ):ℂ)=(D.b j:ℂ)
    simp [nextCenter,hj.ne]
  exact diff ((agree_before bad).trans common.symm)

theorem MeasuredChart.descendant_weight {D E : MeasuredChart} (path : D.Descendant E) :
    D.P.e=E.P.e ∧ D.K≤E.K := by
  induction path with
  | root => exact ⟨rfl,le_rfl⟩
  | child prev a ih => exact ⟨ih.1,ih.2.trans (MeasuredChart.weight_le_child _ a)⟩

/-- Every projected chart at or below the terminal site satisfies the weight
condition required for the falling factorials in (M4). -/
theorem GermPair.Node.issued_descendant_weight {A : GermPair} (x : A.Node) {d : ℕ}
    (hl : A.cs.length=d) (weight : A.P.e*(d-1)+d*x.p≤A.P.system.chartWeight x.bc x.p)
    (a : ℝ) {D : MeasuredChart} (path : (x.issuedChart a).Descendant D) :
    D.P.e*(d-1)≤D.K := by
  have hp : x.projectedChart.Descendant D :=
    (MeasuredChart.Descendant.root.child a).trans path
  obtain ⟨he,mono⟩ := MeasuredChart.descendant_weight hp
  have h := (joint_derivative_faces A.P A.Q A.common A.analyticInput A.analyticOutput
    A.realInputGerm A.realOutputGerm x.b x.beyond x.tangent A.cs A.projection x.mass).choose_spec.2.2.2
  change A.Q.system.chartWeight x.bc x.p = A.P.system.chartWeight x.bc x.p-A.cs.length*x.p at h
  rw [←he]
  apply le_trans _ mono
  change A.Q.e*(d-1)≤A.Q.system.chartWeight x.bc x.p
  rw [← A.common,h,hl]
  omega

end MixedLoewner.PuiseuxSheets
