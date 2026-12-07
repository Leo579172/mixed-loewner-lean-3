import MixedLoewner.LowRankProperSplit
import MixedLoewner.RetainedSectorEndpoint
import MixedLoewner.RetainedDriftChild
import MixedLoewner.RetainedNextPrimitive
import MixedLoewner.RetainedFirstPrimitive

/-! # Completed primitive comparisons at the actual retained normalization

The pure, constant, and drift alternatives use the same actual cutoffs.
The integration constant is preserved by paired-mode absorption and each
child rank is produced by the corrected physical companion calculation.
-/
noncomputable section
open Complex Polynomial Filter Finset
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Drift PolynomialSites RamifiedTrace Characteristic

variable {D : MeasuredChart} {d R L : ℕ} {v μ : Fin d → ℝ} {U : ℂ → ℝ} {sg : Bool}

/-- Input profile of the residual of one particular cutoff. -/
def RetainedCutoffFit.InputProfile {k : ℕ} (T : RetainedCutoffFit R v μ U D k L sg)
    (F : ℝ[X]) (N : ℝ×ℝ→ℝ) : Prop :=
  ∀ a : ℝ, AnalyticAt ℝ N (0,a) ∧ N (0,a)=F.eval a ∧
    Carries D.B D.P.e D.p (D.K+d*D.p) a (U-kernel v T.waves) N

/-- The analytic information retained as one passes from one cutoff to the
next. A positive scalar identifies the present primitive exactly. -/
def RetainedPhysicalReady (R : ℕ) (D : MeasuredChart) (v μ : Fin d → ℝ) (U : ℂ → ℝ) (L : ℕ)
    (sg : Bool) (k : ℕ) (A : ℝ[X]) (_kind : ℝ → SiteKind) : Prop :=
  ∃ (T : RetainedCutoffFit R v μ U D k L sg) (F : ℝ[X]) (N : ℝ×ℝ→ℝ) (s : ℝ),
    0<s ∧ A=Polynomial.C s*(derivative^[d-k]) F ∧ T.InputProfile F N

theorem comparison_of_retained_physical_ready
    (hR : R<d) (hv : Function.Injective v) (hw : ∀ i,0<μ i) (hU : AnalyticAt ℝ U 0)
    (weight : D.P.e*R≤D.K) (witness : RetainedCutoffWitness R v μ U D L sg)
    (k : Fin d) (A : ℝ[X]) (kind : ℝ→SiteKind) (hk : 0<k.val) (hL : k.val<L)
    (ready : RetainedPhysicalReady R D v μ U L sg k.val A kind) :
    Nonempty (RetainedFittedComparison R D (RetainedCutoffWitness R v μ U) (RetainedPhysicalReady R D v μ U L sg)
      L sg v μ hv hw k A kind) := by
  obtain ⟨T,F,N,s,sp,old,profile⟩ := ready
  let δ := D.p-D.P.e
  let h := D.K-D.P.e*R
  let n := T.weight-(D.P.e*R+k.val*δ)
  have dom := T.normalized_domain hv hR witness.1 witness.2.1 witness.2.2.1
  have wh : D.P.e*R+h = D.K := Nat.add_sub_of_le weight
  have wn : D.P.e*R+k.val*δ+n = T.weight := Nat.add_sub_of_le dom.2.2.2
  have inp (a : ℝ) : Carries D.B D.P.e D.p (D.P.e*R+h+d*D.p) a (U-kernel v T.waves) N :=
    wh ▸ (profile a).2.2
  have out (a : ℝ) : Carries D.B D.P.e D.p (D.P.e*R+k.val*δ+n) a (characteristicY v μ (kernel v T.waves)) T.profile :=
    wn ▸ (T.measured a).2.2
  refine ⟨⟨D.P.e,δ,h,n,F,T.polynomial,s,sp,old,T.degree,T.sign,(hL.trans witness.1).le,fun _=>dom.2.2.1,?_,?_,?_⟩⟩
  · dsimp only
    intro nz a _ regular _
    exact D.retainedPolynomial_measured_child_on_assignment hR k v μ hv hw hU witness hL.le
      T.waves T.amplitudes T.analytic T.shape (profile a).1 (T.measured a).1 (inp a) (out a)
      F T.polynomial (fun x=>(profile x).2.1) (fun x=>(T.measured x).2.1) nz regular
  · dsimp only
    intro nz a _ _ _ _
    exact (D.retainedDrift_measured_child_on_assignment hR v μ hv hw hU witness
      T.waves T.amplitudes T.analytic T.shape (profile a).1 (T.measured a).1 (inp a) (out a)
      T.polynomial T.degree (fun x=>(T.measured x).2.1) nz).2
  · dsimp only
    intro hp noDrift
    obtain ⟨J⟩ := witness.2.2.2 D .root (k.val+1) hL
    obtain ⟨F',P',carry,new⟩ := RetainedCutoffFit.next_primitive k (hL.trans witness.1) hR T J witness.1
      witness.2.1 witness.2.2.1 hv hw hU weight F N profile
      (by simpa only [Nat.sub_sub] using hp) (by simpa only [Nat.sub_sub] using noDrift)
    refine ⟨J,F',P',_,hp,?_,carry⟩
    simpa only [Nat.sub_sub,show d-(k.val+1)=d-1-k.val by omega] using new

/-- From the two local absorption operations to all positive-rank physical
rows on the separating chart. The cutoff-zero polynomial is the one in F2. -/
theorem primitive_rows_of_retained_fits
    (hR : R<d) (hv : Function.Injective v) (hw : ∀ i,0<μ i) (sum : ∑ i,μ i=1) (hU : AnalyticAt ℝ U 0)
    (projected : characteristicH v U =ᶠ[𝓝 0] realInput D.F)
    (weight : D.P.e*R≤D.K) (rank : 0<L) (witness : RetainedCutoffWitness R v μ U D L sg)
     :
    D.RetainedPrimitiveRows R v μ U L sg := by
  intro I
  dsimp only
  intro later tie
  obtain ⟨J⟩ := witness.2.2.2 D .root 1 rank
  obtain ⟨pos,der,_,F,N,first,carry⟩ :=
    I.first_primitive_of_pair J ((rank.trans witness.1).trans hR) (rank.trans witness.1) witness.2.1 witness.2.2.1 weight hv hw sum
      hU projected later tie
  filter_upwards [D.unit_charges (characteristicY v μ U)] with t unit
  intro identity grants
  apply proper_split_from_retained_comparisons R (RetainedPhysicalReady R D v μ U L sg)
    hv hw unit grants rank (witness.1.trans hR).le (fun _ _ _ a _ _ => witness.descend (Descendant.child Descendant.root a))
    (comparison_of_retained_physical_ready hR hv hw hU weight witness) pos der
  · simpa only [D.measure_child] using identity
  · exact ⟨J,F,N,_,pos,first,carry⟩

end MixedLoewner.PuiseuxSheets.MeasuredChart
