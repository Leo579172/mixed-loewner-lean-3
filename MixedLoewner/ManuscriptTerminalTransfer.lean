import MixedLoewner.ManuscriptBranchCount
import MixedLoewner.ManuscriptMeasuredInduction

/-! # Entry of a genuine terminating site into the signed packet induction -/
noncomputable section
open Complex Filter Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets
open Characteristic PolynomialSites Crossings RamifiedTrace

/-- Projected Puiseux chart with the center of the true input packet. -/
def GermPair.Node.projectedChart {A : GermPair} (x : A.Node) : MeasuredChart where
  F := A.output
  P := A.Q
  realGerm := A.realOutputGerm
  b := x.b
  p := x.p
  positive := lt_of_le_of_lt A.P.positive x.beyond
  tangent := x.tangent 0 (Nat.zero_le _)

/-- The actual measured projected packet at the issuing site. -/
def GermPair.Node.issuedChart {A : GermPair} (x : A.Node) (a : ℝ) :=
  x.projectedChart.child a

theorem GermPair.Node.issued_measure {A : GermPair} (x : A.Node) (a : ℝ) (Y : ℂ→ℝ) (t : ℝ) :
    (x.issuedChart a).measure Y t = x.siteCharge Y t a := by
  let D := x.issuedChart a
  have eqfield : D.field Y t=A.sliceField Y t := by
    unfold MeasuredChart.field GermPair.sliceField
    rw [show D.P.e=A.P.e from A.common.symm]
    rfl
  have eqbc : D.bc=nextCenter x.bc x.p (a:ℂ) := nextCenter_coe x.b x.p a
  change D.measure Y t=_
  simp only [MeasuredChart.measure,eqfield,eqbc]
  rfl

theorem GermPair.Node.issued_odd_count {A : GermPair} (x : A.Node) (a : ℝ) :
    (x.issuedChart a).oddCount=x.childOddCount a := by
  have eqbc : (x.issuedChart a).bc=nextCenter x.bc x.p (a:ℂ) := nextCenter_coe x.b x.p a
  simp only [MeasuredChart.oddCount,GermPair.Node.childOddCount,eqbc]
  rfl

theorem GermPair.Node.issued_exterior_sign {A : GermPair} (x : A.Node) (a : ℝ) :
    posSign (x.issuedChart a).face.leadingCoeff=posSign (unitValue (faceLevel x.g A.cs.length 0) a) := by
  have face : x.projectedChart.face=faceLevel x.g A.cs.length 0 := by
    apply Polynomial.map_injective ofRealHom ofRealHom.injective
    exact x.projectedChart.face_map.trans (by simpa only [faceLevel,Nat.sub_zero] using x.projectedFace.symm)
  change posSign (x.projectedChart.child a).face.leadingCoeff=_
  rw [x.projectedChart.child_face_unit,face]

/-- A true terminating derivative yields the exact raw weighted profile required
by the terminal M5/M6 calculation on the projected child. -/
theorem GermPair.Node.issued_raw_profile {A : GermPair} (x : A.Node) {d : ℕ} (hl : A.cs.length=d)
    (weight : A.P.e*(d-1)+d*x.p ≤ A.P.system.chartWeight x.bc x.p)
    (i : Fin d) (a : ℝ) :
    ∃ (h : ℕ) (G : ℝ×ℝ→ℝ), AnalyticAt ℝ G (0,a) ∧
      Carries (realCenter x.b x.p) (x.issuedChart a).P.e x.p
        ((x.issuedChart a).P.e*(d-1)+h+d*x.p) a (realInput A.input) G ∧
      iteratedDeriv (d-1-i.val) (fun u=>G (0,u)) a=(faceLevel x.g A.cs.length (i.val+1)).eval a := by
  let I : MeasuredChart := ⟨A.input,A.P,A.realInputGerm,x.b,x.p,lt_of_le_of_lt A.P.positive x.beyond,
    x.tangent 0 (Nat.zero_le _)⟩
  have iface : I.face=x.g := Polynomial.map_injective ofRealHom ofRealHom.injective (I.face_map.trans x.inputFace.symm)
  let K := A.P.system.chartWeight x.bc x.p
  refine ⟨K-(A.P.e*(d-1)+d*x.p),I.H,(I.profile a).1,?_,?_⟩
  · rw [show (x.issuedChart a).P.e=A.P.e from A.common.symm,
      show A.P.e*(d-1)+(K-(A.P.e*(d-1)+d*x.p))+d*x.p=K by change _ ≤ K at weight; omega]
    exact (I.profile a).2.2
  · have g0 : (fun u=>I.H (0,u))=x.g.eval := funext fun u => (I.profile u).2.1.trans (iface ▸ rfl)
    rw [g0,iterated_polynomial_eval,hl,faceLevel,show d-1-i.val=d-(i.val+1) by omega]

namespace MeasuredChart

/-- A grant at a separating chart identifies a measured child, its physical
cutoff witness and a rank within the parent's budget. -/
def IssuedToChild (D : MeasuredChart) (W : MeasuredChart→ℕ→Bool→Prop)
    (Y : ℂ→ℝ) (t : ℝ) (L : ℕ) : SignedInduction.Assigned :=
  fun q j s => ∃ a : ℝ, ∃ u, q = (D.child a).packet t Y u ∧ j≤L ∧
    j<(D.child a).oddCount ∧ W (D.child a) j s

open private firstExit executeChain SmallerBounds from MixedLoewner.SignedInduction

/-- Consume the genuine polynomial comparison with exactly the grants available
from induction on the smaller odd packets of this physical split. -/
theorem sliceCap_of_witnessed_split (D : MeasuredChart) (W : MeasuredChart→ℕ→Bool→Prop)
    (Y : ℂ→ℝ) (t : ℝ) (L : ℕ) (sg : Bool) (u)
    (decision : SignedInduction.Split (D.IssuedToChild W Y t L) (D.packet t Y u) L sg)
    (grants : D.ChildGrants W Y t L) : D.SliceCap Y t L sg := by
  let p := D.packet t Y u
  change p.charge ≤ Drift.signedCap p.arcs L p.rightSign sg
  cases decision with
  | dominated a b c ext v degree hd hs run var =>
    obtain ⟨hb,he⟩ := FirstComparison.dominantComparison run var
    exact SignedInduction.relax_rank p degree L ext sg hd hs (firstExit p degree ext hb he)
  | tied a b ext cuts degree hd hs parts count =>
    obtain ⟨hb,he⟩ := FirstComparison.tiedComparison parts count
    exact SignedInduction.relax_rank p degree L ext sg hd hs (firstExit p degree ext hb he)
  | measured degree s hd hs bd eq =>
    exact SignedInduction.relax_rank p degree L s sg hd hs (firstExit p degree s bd eq)
  | primitive sites rows smaller first chain =>
    apply executeChain _ smaller chain (by decide) (by simpa using first)
    intro q _ j s pos grant
    obtain ⟨a,v,rfl,rank,large,wit⟩ := grant
    exact grants a j s pos rank large wit

end MeasuredChart
end MixedLoewner.PuiseuxSheets
