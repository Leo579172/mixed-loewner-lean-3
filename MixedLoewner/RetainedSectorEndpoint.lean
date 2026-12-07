import MixedLoewner.AllDegreeAnalyticBridge
import MixedLoewner.RetainedFirstPrimitive
import MixedLoewner.RetainedCutoffDomain

/-! # Prepared sectors from retained positive exits

Every non-short positive exit has rank strictly below `R` when the initial
input packet has mass at most `d+R`. This includes rank one and avoids a
separate argument using the old normalization. The usual measured packet
induction can therefore be restricted to the actual retained ranks.
-/
noncomputable section
open Complex Filter Polynomial Finset Classical
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets
open Characteristic PolynomialSites Crossings RamifiedTrace
open private capComparison short_cap from MixedLoewner.TerminalWaveHigherExit

/-- A terminating positive derivative rank, including rank one. -/
def GermPair.Node.positiveExit {A : GermPair} (x : A.Node) (i : ℕ) (a : ℝ) : Prop :=
  0 < i ∧ i < A.cs.length ∧ i < (faceLevel x.g A.cs.length i).rootMultiplicity a ∧
    (faceLevel x.g A.cs.length (i+1)).rootMultiplicity a=0

theorem GermPair.Node.positive_exit_degree {A : GermPair} (x : A.Node) {i : ℕ} {a : ℝ}
    (he : x.positiveExit i a) (many : i<x.childOddCount a) : A.cs.length+i<x.g.natDegree := by
  obtain ⟨_,hi,hdeep,_⟩ := he
  have hp := (projected_order_sign x.g hi.le a hdeep).1
  have hb := (x.childOdd_info a).1
  have hdeg := faceLevel_degree x.g A.cs.length 0 x.degree
  have hr : (faceLevel x.g A.cs.length 0).rootMultiplicity a≤(faceLevel x.g A.cs.length 0).natDegree := by
    rw [←Polynomial.count_roots]
    exact (Multiset.count_le_card _ _).trans (Polynomial.card_roots' _)
  omega

theorem GermPair.Node.retained_parent_weight (A : GermPair) (x : A.Node) {d R : ℕ}
    (len : A.cs.length=d) (hin : A.P.e*(d+R)≤A.P.system.chartWeight 0 A.P.e) :
    A.P.e*R+d*x.p≤A.P.system.chartWeight x.bc x.p := by
  have base := x.weight_from_initial A
  have size : d≤(A.P.system.contactPacket x.bc x.p).card := (len ▸ x.mass).le
  have height : x.p-A.P.e+A.P.e=x.p := Nat.sub_add_cancel x.beyond.le
  have diff := Nat.mul_le_mul_left (x.p-A.P.e) size
  rw [Nat.mul_add] at hin
  nlinarith

theorem retained_exit_terms (A : GermPair) (x : A.Node) {d R : ℕ} (hd : 0<d)
    (c w : Fin d → ℝ) (hc : Function.Injective c) (hw : ∀ i,0<w i)
    (perm : A.cs.Perm ((Finset.univ : Finset (Fin d)).toList.map c)) (hs : ∑ i,w i=1)
    (iso : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput A.output z=0 → characteristicY c w (realInput A.input) z≠0)
    (mass : x.g.natDegree≤d+R)
    (higher : ∀ i a, x.positiveExit i a → i<R → i<x.childOddCount a →
      ∀ᶠ t : ℝ in 𝓝[>] 0, x.siteCharge (characteristicY c w (realInput A.input)) t a ≤ x.exitCap i a) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, FaceTerminals capComparison x.g A.cs.length
      (x.charge (A.Q.system.sliceWeight t (A.sliceField (characteristicY c w (realInput A.input)) t))) := by
  let r := faceLevel x.g A.cs.length 0
  let s := faceLevel x.g A.cs.length 1
  let Y := characteristicY c w (realInput A.input)
  let W t := A.Q.system.sliceWeight t (A.sliceField Y t)
  have hl : A.cs.length=d := by simpa [Finset.length_toList] using perm.length_eq
  have one (a : ℝ) : ∀ᶠ t : ℝ in 𝓝[>] 0, s.rootMultiplicity a=0 →
      x.charge (W t) a = ChartAssembly.alternating (r.rootMultiplicity a)
        (posSign (unitValue r a)) (posSign (s.eval a)) := by
    by_cases hn : s.rootMultiplicity a=0
    · have he : s.eval a ≠ 0 := fun hh => faceLevel_ne _ _ _ x.degree (rootMultiplicity_eq_zero_iff.mp hn hh)
      exact (x.all_zero_exit A (by omega) c w perm hs a he).mono fun _ ht _ => ht
    · exact Eventually.of_forall fun _ h => (hn h).elim
  let exit (j : ℕ) (a : ℝ) := 0<j ∧ j < (faceLevel x.g A.cs.length j).rootMultiplicity a ∧
    (faceLevel x.g A.cs.length (j+1)).rootMultiplicity a=0
  have each (j : Fin d) (a : ℝ) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, exit j.val a → x.siteCharge Y t a ≤ x.exitCap j.val a := by
    by_cases he : exit j.val a
    · apply Eventually.mono _ (fun t h _ => h)
      change ∀ᶠ t : ℝ in 𝓝[>] 0, x.siteCharge Y t a ≤ x.exitCap j.val a
      by_cases small : x.childOddCount a≤j.val
      · exact short_cap A x Y _ _ small
      · have hex : x.positiveExit j.val a := ⟨he.1,hl ▸ j.isLt,he.2⟩
        have deg := x.positive_exit_degree hex (lt_of_not_ge small)
        exact higher _ _ hex (by omega) (lt_of_not_ge small)
    · exact Eventually.of_forall fun _ hx => (he hx).elim
  have allj : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j : Fin d, ∀ a∈faceRoots x.g A.cs.length,
      exit j.val a → x.siteCharge Y t a ≤ x.exitCap j.val a :=
    eventually_all.mpr fun j => (Filter.eventually_all_finset _).mpr (fun a _ => each j a)
  filter_upwards [(Filter.eventually_all_finset r.roots.toFinset).mpr (fun a _ => one a),allj,A.physical_unit_charges Y]
    with t hzero hp unit
  constructor
  · intro a hr he
    have ha : a∈r.roots.toFinset := by
      change 0<r.rootMultiplicity a at hr
      simpa only [Multiset.mem_toFinset,←Multiset.count_pos,Polynomial.count_roots] using hr
    exact ⟨_,rfl,hzero a ha he⟩
  · intro i hi hid a hdeep hnext
    have ha : a∈faceRoots x.g A.cs.length := by
      apply Finset.mem_biUnion.mpr
      refine ⟨i,Finset.mem_range.mpr (by omega),?_⟩
      simpa only [Multiset.mem_toFinset,←Multiset.count_pos,Polynomial.count_roots] using hi.trans hdeep
    let packet := A.Q.system.measuredPacket unit (nextCenter x.bc x.p (a:ℂ)) (x.p+1) (posSign (unitValue r a))
    exact ⟨packet,rfl,rfl,(x.childOdd_info a).2.symm,hp ⟨i,hl ▸ hid⟩ a ha ⟨hi,hdeep,hnext⟩⟩


theorem ray_bound_of_retained_exits (A : GermPair) (x : A.Node) {d R : ℕ} (hd : 0<d)
    (c w : Fin d → ℝ) (hc : Function.Injective c) (hw : ∀ i,0<w i)
    (perm : A.cs.Perm ((Finset.univ : Finset (Fin d)).toList.map c)) (hs : ∑ i,w i=1)
    (bs : List ℂ) (hlen : bs.length=d)
    (hi : Analytic.IsolatedZero (Analytic.mixed bs (Analytic.asComplex (realInput A.input))))
    (iso : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput A.output z=0 → characteristicY c w (realInput A.input) z≠0)
    (mass : x.g.natDegree≤d+R)
    (higher : ∀ y, x.Reaches y → ∀ i a, y.positiveExit i a → i<R → i<y.childOddCount a →
      ∀ᶠ t : ℝ in 𝓝[>] 0, y.siteCharge (characteristicY c w (realInput A.input)) t a ≤ y.exitCap i a) :
    let Y := characteristicY c w (realInput A.input)
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∑ z ∈ A.Q.system.sliceSites x.bc x.p t, crossingCharge (A.sliceField Y t) z ≤
      (d:ℤ)-x.inputCount := by
  have hl : A.cs.length=d := by simpa [Finset.length_toList] using perm.length_eq
  simpa only [hl] using eventually_physical_ray_bound_on A x bs (hlen.trans hl.symm) hi _ capComparison
    x.Reaches .start (fun _ a hm h => h.next a hm)
    (fun y h => retained_exit_terms A y hd c w hc hw perm hs iso (h.degree_le.trans mass) (higher y h))


theorem sector_bound_of_retained_exits (A : GermPair) {d R : ℕ} (hd : 0<d)
    (c w : Fin d → ℝ) (hc : Function.Injective c) (hw : ∀ i,0<w i)
    (perm : A.cs.Perm ((Finset.univ : Finset (Fin d)).toList.map c)) (hs : ∑ i,w i=1)
    (bs : List ℂ) (hlen : bs.length=d)
    (hi : Analytic.IsolatedZero (Analytic.mixed bs (Analytic.asComplex (realInput A.input))))
    (iso : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput A.output z=0 → characteristicY c w (realInput A.input) z≠0)
    (mass : A.axisMass≤d+R) (hm : A.cs.length<A.axisMass)
    (higher : ∀ y, (A.axisNode hm).Reaches y → ∀ i a, y.positiveExit i a → i<R → i<y.childOddCount a →
      ∀ᶠ t : ℝ in 𝓝[>] 0, y.siteCharge (characteristicY c w (realInput A.input)) t a ≤ y.exitCap i a) :
    ∃ R : ℝ, 0<R ∧ ∀ δ : ℝ, 0<δ → δ≤R → ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      Analytic.chartCharge (fun v : ℝ =>
        let z : ℂ := ⟨ρ,ρ*v⟩
        (⟨realInput A.output z, characteristicY c w (realInput A.input) z⟩:ℂ)) δ ≤
        (d:ℤ)-(A.axisRealCount:ℤ) := by
  have nodeMass : (A.axisNode hm).g.natDegree≤d+R :=
    (A.axisNode hm).degree_eq_mass.trans_le mass
  let Y := characteristicY c w (realInput A.input)
  obtain ⟨R,hR,hcharge⟩ := axis_sector_charge A hm Y
  refine ⟨R,hR,fun δ hδ hδ' => ?_⟩
  apply eventually_of_power A.P.positive
  filter_upwards [hcharge δ hδ hδ',ray_bound_of_retained_exits A (A.axisNode hm) hd c w hc hw perm hs
      bs hlen hi iso nodeMass higher] with t h bound
  exact h.le.trans bound


theorem GermPair.Node.issued_raw_profile_at_degree {A : GermPair} (x : A.Node) {d R : ℕ} (hl : A.cs.length=d)
    (weight : A.P.e*R+d*x.p ≤ A.P.system.chartWeight x.bc x.p)
    (i : Fin d) (a : ℝ) :
    ∃ (h : ℕ) (G : ℝ×ℝ→ℝ), AnalyticAt ℝ G (0,a) ∧
      Carries (realCenter x.b x.p) (x.issuedChart a).P.e x.p
        ((x.issuedChart a).P.e*R+h+d*x.p) a (realInput A.input) G ∧
      iteratedDeriv (d-1-i.val) (fun u=>G (0,u)) a=(faceLevel x.g A.cs.length (i.val+1)).eval a := by
  let I : MeasuredChart := ⟨A.input,A.P,A.realInputGerm,x.b,x.p,lt_of_le_of_lt A.P.positive x.beyond,
    x.tangent 0 (Nat.zero_le _)⟩
  have iface : I.face=x.g := Polynomial.map_injective ofRealHom ofRealHom.injective (I.face_map.trans x.inputFace.symm)
  let K := A.P.system.chartWeight x.bc x.p
  refine ⟨K-(A.P.e*R+d*x.p),I.H,(I.profile a).1,?_,?_⟩
  · rw [show (x.issuedChart a).P.e=A.P.e from A.common.symm,
      show A.P.e*R+(K-(A.P.e*R+d*x.p))+d*x.p=K by change _ ≤ K at weight; omega]
    exact (I.profile a).2.2
  · have g0 : (fun u=>I.H (0,u))=x.g.eval := funext fun u => (I.profile u).2.1.trans (iface ▸ rfl)
    rw [g0,iterated_polynomial_eval,hl,faceLevel,show d-1-i.val=d-(i.val+1) by omega]

namespace MeasuredChart

def RetainedPrimitiveRows {d : ℕ} (D : MeasuredChart) (R : ℕ) (c w : Fin d→ℝ) (U : ℂ→ℝ)
    (L : ℕ) (sg : Bool) : Prop :=
  ∀ (F : RetainedCutoffFit R c w U D 0 L sg),
    let n := D.K+(D.p-D.P.e)
    n≤F.weight → (n=F.weight → F.polynomial.natDegree=0) →
    let G := D.firstPaperPrimitive (((D.K+D.p:ℕ):ℝ)/D.P.e) F.polynomial n F.weight
    let Y := characteristicY c w U
    ∀ᶠ t : ℝ in 𝓝[>] 0, D.measure Y t=1+∑ a∈G.roots.toFinset,(D.P.childMeasure D.b D.p Y t a-1) →
      D.ChildGrants (RetainedCutoffWitness R c w U) Y t L → D.SliceCap Y t L sg

open private fits_sum from MixedLoewner.FirstWeightComparison

/-- Kernel dominance and a nonconstant tie close directly; the genuine F2
row discharges the entry premise of the remaining primitive comparisons. -/
theorem decision_of_retained_primitive_rows (D : MeasuredChart) {d R : ℕ} (hR : R<d) (c w : Fin d→ℝ)
    (sum : ∑ i,w i=1) (U : ℂ→ℝ) (hU : AnalyticAt ℝ U 0)
    (proj : characteristicH c U =ᶠ[𝓝 0] realInput D.F)
    (iso : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput D.F z=0 → characteristicY c w U z≠0)
    (L : ℕ) (sg : Bool) (rank : 0<L) (wit : RetainedCutoffWitness R c w U D L sg) (prim : D.RetainedPrimitiveRows R c w U L sg) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, D.ChildGrants (RetainedCutoffWitness R c w U) (characteristicY c w U) t L →
      D.SliceCap (characteristicY c w U) t L sg := by
  let n := D.K+(D.p-D.P.e)
  let Y := characteristicY c w U
  obtain ⟨F⟩ := wit.2.2.2 D .root 0 (Nat.zero_le _)
  let K := characteristicY c w (kernel c F.waves)
  have hd := (Nat.zero_le L).trans_lt (wit.1.trans hR)
  have row := D.first_row_of_matched_waves hd wit.2.1 wit.2.2.1 c w sum U hU proj
    F.waves F.amplitudes F.analytic F.shape (by simpa using F.jets) F.measured
  by_cases pure : n≤F.weight ∧ (n=F.weight → F.polynomial.natDegree=0)
  · filter_upwards [(row pure.1 pure.2).2.2,prim F pure.1 pure.2] with t eq finish
    exact finish eq
  obtain ⟨S,raw,profile⟩ := D.fitted_primitive_normalized hd wit.2.1 wit.2.2.1 c w sum U hU proj
    F.waves F.amplitudes _ F.analytic F.shape (by simpa using F.jets) F.weight F.profile
    (fun a=>⟨(F.measured a).1,(F.measured a).2.2⟩)
  have ker : D.Fits K F.profile F.weight := fun a=>(F.measured a).2.2.mono fun z H ht _=>H ht
  let Z (z : ℝ×ℝ) := z.1^(n-min n F.weight)*S z+z.1^(F.weight-min n F.weight)*F.profile z
  have fit : D.Fits Y Z (min n F.weight) := by
    simpa only [K,sub_add_cancel] using fits_sum D raw ker (min n F.weight) (min_le_left _ _) (min_le_right _ _)
  have az (a : ℝ) : AnalyticAt ℝ Z (0,a) :=
    ((analyticAt_fst.pow _).mul (profile a).1).add ((analyticAt_fst.pow _).mul (F.measured a).1)
  -- These two alternatives never use a grant, so their assigned predicate can
  -- be specialized to the true child assignments once the slice is fixed.
  let noGrant : SignedInduction.Assigned := fun _ _ _=>False
  have no : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ u, SignedInduction.Split noGrant (D.packet t Y u) L sg := by
    by_cases small : F.weight<n
    · apply D.dominant_split noGrant fit iso F.polynomial F.nonzero _ F.degree F.sign
      intro a
      exact ⟨az a,by simp [Z,min_eq_right small.le,(F.measured a).2.1,zero_pow (Nat.sub_ne_zero_of_lt small)]⟩
    · have le : n≤F.weight := Nat.le_of_not_gt small
      have equal : n=F.weight := Classical.byContradiction (fun ne => pure ⟨le,fun h=>(ne h).elim⟩)
      have nonconstant : 0<F.polynomial.natDegree := Nat.pos_of_ne_zero (fun hz => pure ⟨le,fun _=>hz⟩)
      have pos : 0<((D.K+D.p:ℕ):ℝ)/D.P.e := div_pos
        (by exact_mod_cast (show 0<D.K+D.p by have := D.positive; omega)) (by exact_mod_cast D.P.positive)
      apply D.tied_split noGrant fit iso nonconstant pos (derivative_zeroPrimitive _) _ F.degree F.sign
      intro a
      exact ⟨az a,by simp [Z,equal,(profile a).2,(F.measured a).2.1]⟩
  filter_upwards [no] with t ex
  obtain ⟨u,closed⟩ := ex
  exact fun _=>closed.cap_without_grants rank


end MeasuredChart
end MixedLoewner.PuiseuxSheets
