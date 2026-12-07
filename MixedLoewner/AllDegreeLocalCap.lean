import MixedLoewner.RetainedSectorEndpoint
import MixedLoewner.RetainedPhysicalComparisons
import MixedLoewner.LowRankRawCutoff
import MixedLoewner.MeasuredWeightGrowth

/-! # The actual local cap in the low-degree range

The finite retained decomposition and its transported residual now supply
every physical comparison used in the signed induction. No continuation
hypothesis is assumed. The proof consumes the initial normalization and
the actual tangent multiplicity bound from the effective input.
-/
noncomputable section
open Complex Filter Set Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets
open Characteristic PolynomialSites Crossings RamifiedTrace Analytic

theorem GermPair.Node.issued_descendant_weight_at_degree {A : GermPair} (x : A.Node) {d R : ℕ}
    (hl : A.cs.length=d) (weight : A.P.e*R+d*x.p≤A.P.system.chartWeight x.bc x.p)
    (a : ℝ) {D : MeasuredChart} (path : (x.issuedChart a).Descendant D) :
    D.P.e*R≤D.K := by
  have hp : x.projectedChart.Descendant D :=
    (MeasuredChart.Descendant.root.child a).trans path
  obtain ⟨he,mono⟩ := MeasuredChart.descendant_weight hp
  have h := (joint_derivative_faces A.P A.Q A.common A.analyticInput A.analyticOutput
    A.realInputGerm A.realOutputGerm x.b x.beyond x.tangent A.cs A.projection x.mass).choose_spec.2.2.2
  change A.Q.system.chartWeight x.bc x.p = A.P.system.chartWeight x.bc x.p-A.cs.length*x.p at h
  rw [←he]
  apply le_trans _ mono
  change A.Q.e*R≤A.Q.system.chartWeight x.bc x.p
  rw [← A.common,h,hl]
  omega


theorem GermPair.Node.issued_retained_cutoff_witness {A : GermPair} (x : A.Node) {d R : ℕ} (hR : R<d) (hl : A.cs.length=d)
    (weight : A.P.e*R+d*x.p ≤ A.P.system.chartWeight x.bc x.p)
    (c w : Fin d→ℝ) (hc : Function.Injective c) (hw : ∀ i,0<w i)
    (i : Fin d) (hiR : i.val<R) (a : ℝ) (nz : (faceLevel x.g A.cs.length (i.val+1)).eval a ≠ 0) :
    MeasuredChart.RetainedCutoffWitness R c w (realInput A.input) (x.issuedChart a) i.val
      (posSign ((faceLevel x.g A.cs.length (i.val+1)).eval a)) := by
  obtain ⟨h,G,hG,car,der⟩ := x.issued_raw_profile_at_degree hl weight i a
  have ep : (x.issuedChart a).P.e=A.P.e := A.common.symm
  rw [←der]
  exact (x.issuedChart a).retainedCutoffWitness_of_raw hR i hiR (ep ▸ x.beyond) (Nat.lt_succ_self _)
    x.b (fun j hj=>x.tangent j (ep ▸ hj)) (fun j hj=>by change j<x.p at hj; change nextCenter x.b x.p a j=_; simp [nextCenter,hj.ne])
    (by change nextCenter x.b x.p a x.p=a; simp [nextCenter]) c w hc hw (realInput A.input) (A.input_analytic)
    hG car (der.trans_ne nz)


/-- The branch-sensitive physical sector cap at normalization `d+R`,
with all fits, comparisons and residual estimates constructed. -/
theorem prepared_sector_at_low_degree (d R : ℕ) (hd : 0<d) (hR : R<d) :
    DegreePreparedSectorCap d (d+R) (d+R) := by
  intro A c w hc hw perm hs bs len hi iso weight high mass
  have hl : A.cs.length=d := by simpa [Finset.length_toList] using perm.length_eq
  have U := A.input_analytic
  have proj : characteristicH c (realInput A.input) =ᶠ[𝓝 0] realInput A.output := by
    have hh := directions_perm U (perm.map transDirection)
    apply EventuallyEq.trans _ A.projection
    simpa only [List.map_map,Function.comp_def] using hh.symm
  apply sector_bound_of_retained_exits A hd c w hc hw perm hs bs len hi iso mass high
  intro x reach i a exit retained many
  let s := posSign ((faceLevel x.g A.cs.length (i+1)).eval a)
  let D := x.issuedChart a
  let Y := characteristicY c w (realInput A.input)
  let W := MeasuredChart.RetainedCutoffWitness R c w (realInput A.input)
  have nz : (faceLevel x.g A.cs.length (i+1)).eval a≠0 := fun hz =>
    faceLevel_ne _ _ _ x.degree (rootMultiplicity_eq_zero_iff.mp exit.2.2.2 hz)
  have parentWeight := x.retained_parent_weight A hl weight
  have wit : W D i s := x.issued_retained_cutoff_witness hR hl parentWeight
    c w hc hw ⟨i,hl ▸ exit.2.1⟩ retained a nz
  have result := D.measured_all_rank_induction Y W
    (fun _ _ _ _ _ _ h a _ => h.descend (MeasuredChart.Descendant.root.child a))
    (fun E path _proper L sg occupied _large h => by
      have ef := (MeasuredChart.descendant_center_data path).2.1
      change E.F=A.output at ef
      have enough := x.issued_descendant_weight_at_degree hl parentWeight a path
      have own := MeasuredChart.primitive_rows_of_retained_fits hR hc hw hs U
        (ef ▸ proj) enough occupied h
      exact E.decision_of_retained_primitive_rows hR c w hs (realInput A.input) U
        (ef ▸ proj) (ef ▸ iso) L sg occupied h own)
    i s exit.1 wit
  filter_upwards [result] with t h
  simpa only [MeasuredChart.SliceCap,D,x.issued_measure,x.issued_odd_count,
    x.issued_exterior_sign,s,GermPair.Node.exitCap] using h

end MixedLoewner.PuiseuxSheets
