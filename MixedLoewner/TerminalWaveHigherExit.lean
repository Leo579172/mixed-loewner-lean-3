import MixedLoewner.TerminalWaveRankOne
import MixedLoewner.SmallTerminalRay
import MixedLoewner.InitialTaylorFace

/-! A failure of the prepared ray bound must occur at a higher terminal on
a reachable input node. The witness includes the rank, actual Puiseux site,
number of odd real projected sheets, and a sequence of arbitrarily small
positive slices at which the measured charge exceeds its signed cap. -/
noncomputable section
open Complex Filter Polynomial Finset Classical
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets
open Characteristic PolynomialSites Crossings
private def capComparison : ChartAssembly.Comparisons where
  assigned p k w := p.charge ≤ Drift.signedCap p.arcs k p.rightSign w
  charts p k w _ bound _ := by
    change p.charge ≤ (k:ℤ)+Drift.productJump p.arcs k p.rightSign w at bound
    apply SignedInduction.Split.measured k w le_rfl (fun _ => rfl)
    · exact bound.trans (add_le_add_left (Drift.jump_upper _ _ _ _) _)
    · intro equal
      by_contra ne
      rw [equal] at bound
      unfold Drift.productJump at bound
      split at bound <;> simp_all
      omega

private def projectChart (A : GermPair) (x : A.Node) : MeasuredChart where
  F := A.output
  P := A.Q
  realGerm := A.realOutputGerm
  b := x.b
  p := x.p
  positive := lt_of_le_of_lt A.P.positive x.beyond
  tangent := x.tangent 0 (Nat.zero_le _)


/-- The initial Taylor weight and the sheets still in the packet contribute
separately to the weight at a deeper transverse scale. -/
theorem GermPair.Node.weight_from_initial (A : GermPair) (x : A.Node) :
    A.P.system.chartWeight 0 A.P.e + (x.p-A.P.e)*(A.P.system.contactPacket x.bc x.p).card ≤
      A.P.system.chartWeight x.bc x.p := by
  let e := A.P.e
  let S := A.P.system
  let active := S.contactPacket x.bc x.p
  let gap := x.p-e
  have hp : e < x.p := x.beyond
  have each (i : Fin S.sheets.length) :
      contact (S.coefficients i) 0 e + (if i∈active then gap else 0) ≤
      contact (S.coefficients i) x.bc x.p := by
    by_cases h : i∈active
    · have v : contact (S.coefficients i) x.bc x.p=x.p := (mem_filter.mp h).2
      rw [if_pos h,v]
      have := contact_le (S.coefficients i) 0 e
      dsimp [gap]; omega
    · rw [if_neg h,Nat.add_zero]
      by_contra! small
      have hq := small.trans_le (contact_le _ _ _)
      have neq := differ_at_contact (hq.trans hp)
      apply neq
      have zero := agree_before small
      have bz := x.tangent _ hq.le
      change _ = ((x.b _):ℂ)
      rw [bz]
      simpa using zero
  have total := Finset.sum_le_sum (s:=univ) (fun i _ => each i)
  simpa [System.chartWeight,Finset.sum_add_distrib,Finset.sum_ite_mem,active,S,e,gap,Nat.mul_comm]
    using total

theorem GermPair.Node.rankOne_parent_weight (A : GermPair) (x : A.Node) {d : ℕ} (hd : 1<d)
    (len : A.cs.length=d) (hin : A.P.e*(2*d-1) ≤ A.P.system.chartWeight 0 A.P.e) :
    A.P.e*(d-1)+d*x.p ≤ A.P.system.chartWeight x.bc x.p := by
  have base := x.weight_from_initial A
  have size : d ≤ (A.P.system.contactPacket x.bc x.p).card := by
    change d ≤ (A.P.system.contactPacket (fun j => (x.b j:ℂ)) x.p).card
    exact (len ▸ x.mass).le
  have eq : 2*d-1=(d-1)+d := by omega
  have height : x.p-A.P.e+A.P.e=x.p := Nat.sub_add_cancel x.beyond.le
  have diff := Nat.mul_le_mul_left (x.p-A.P.e) size
  rw [eq,Nat.mul_add] at hin
  nlinarith

inductive GermPair.Node.Reaches {A : GermPair} (x : A.Node) : A.Node → Prop where
  | start : Reaches x x
  | next {y : A.Node} (prev : Reaches x y) (a : ℝ) (hm : A.cs.length<y.g.rootMultiplicity a) :
      Reaches x (y.child a hm)

def GermPair.Node.higherExit {A : GermPair} (x : A.Node) (i : ℕ) (a : ℝ) : Prop :=
  2 ≤ i ∧ i < A.cs.length ∧ i < (faceLevel x.g A.cs.length i).rootMultiplicity a ∧
    (faceLevel x.g A.cs.length (i+1)).rootMultiplicity a=0

def GermPair.Node.exitCap {A : GermPair} (x : A.Node) (i : ℕ) (a : ℝ) : ℤ :=
  Drift.signedCap (x.childOddCount a) i (posSign (unitValue (faceLevel x.g A.cs.length 0) a))
    (posSign ((faceLevel x.g A.cs.length (i+1)).eval a))

def GermPair.Node.siteCharge {A : GermPair} (x : A.Node) (Y : ℂ→ℝ) (t a : ℝ) : ℤ :=
  x.charge (A.Q.system.sliceWeight t (A.sliceField Y t)) a

private theorem physical_one (A : GermPair) (x : A.Node) {d : ℕ} (hd : 1<d)
    (c w : Fin d → ℝ) (hc : Function.Injective c) (hw : ∀ i,0<w i)
    (perm : A.cs.Perm ((Finset.univ : Finset (Fin d)).toList.map c)) (hs : ∑ i,w i=1)
    (iso : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput A.output z=0 → characteristicY c w (realInput A.input) z≠0)
    (weight : A.P.e*(d-1)+d*x.p ≤ A.P.system.chartWeight x.bc x.p)
    (a : ℝ) (nz : (faceLevel x.g A.cs.length 2).eval a≠0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x.siteCharge (characteristicY c w (realInput A.input)) t a ≤ x.exitCap 1 a := by
  let C := projectChart A x
  let D := C.child a
  let U := realInput A.input
  let Y := characteristicY c w U
  let K := A.P.system.chartWeight x.bc x.p
  have hl : A.cs.length=d := by simpa [Finset.length_toList] using perm.length_eq
  have eD : D.P.e=A.P.e := A.common.symm
  let I : MeasuredChart := ⟨A.input,A.P,A.realInputGerm,x.b,x.p,lt_of_le_of_lt A.P.positive x.beyond,
    x.tangent 0 (Nat.zero_le _)⟩
  have iface : I.face=x.g := Polynomial.map_injective ofRealHom ofRealHom.injective (I.face_map.trans x.inputFace.symm)
  let G := I.H
  have hG := (I.profile a).1
  have g0 : (fun u=>G (0,u))=x.g.eval := funext fun u => (I.profile u).2.1.trans (iface ▸ rfl)
  have der : iteratedDeriv (d-2) (fun u=>G (0,u)) a = (faceLevel x.g A.cs.length 2).eval a := by
    rw [g0,iterated_polynomial_eval,hl,faceLevel]
  have carry' : Carries (realCenter x.b x.p) D.P.e x.p
      (D.P.e*(d-1)+(K-(A.P.e*(d-1)+d*x.p))+d*x.p) a U G := by
    rw [eD,show A.P.e*(d-1)+(K-(A.P.e*(d-1)+d*x.p))+d*x.p=K by change _ ≤ K at weight; omega]
    exact (I.profile a).2.2
  have hU : AnalyticAt ℝ U 0 := by
    have emb : AnalyticAt ℝ (fun z : ℂ => ((z.re:ℂ),(z.im:ℂ))) 0 :=
      ((ofRealCLM.analyticAt _).comp (reCLM.analyticAt _)).prod ((ofRealCLM.analyticAt _).comp (imCLM.analyticAt _))
    exact (reCLM.analyticAt _).comp ((A.analyticInput.restrictScalars (𝕜:=ℝ)).comp_of_eq emb (by simp))
  have proj : characteristicH c U =ᶠ[𝓝 0] realInput D.F := by
    have hh := directions_perm hU (perm.map transDirection)
    apply EventuallyEq.trans _ A.projection
    simpa only [List.map_map,Function.comp_def] using hh.symm
  have decision := D.terminal_rankOne_measure (d:=d) hd (eD ▸ x.beyond)
    (show x.p<D.p from Nat.lt_succ_self _) x.b (fun j h => x.tangent j (eD ▸ h))
    (fun j hj => by change nextCenter x.b x.p a j=x.b j; simp [nextCenter,hj.ne])
    (a:=a) (by change nextCenter x.b x.p a x.p=a; simp [nextCenter])
    c w hc hw hs U hU proj hG carry' (der.trans_ne nz) iso
  have face : C.face=faceLevel x.g A.cs.length 0 := by
    apply Polynomial.map_injective ofRealHom ofRealHom.injective
    exact C.face_map.trans (by simpa only [faceLevel,Nat.sub_zero] using x.projectedFace.symm)
  have eqfield (t : ℝ) : D.field Y t=A.sliceField Y t := by
    unfold MeasuredChart.field GermPair.sliceField
    rw [eD]
    rfl
  have eqbc : D.bc=nextCenter x.bc x.p (a:ℂ) := nextCenter_coe x.b x.p a

  filter_upwards [decision] with t h
  have measure : D.measure Y t=x.siteCharge Y t a := by
    simp only [MeasuredChart.measure,eqfield,eqbc]
    rfl
  change D.measure Y t ≤ D.rankOneCap (posSign (iteratedDeriv (d-2) (fun x=>G (0,x)) a)) at h
  rw [measure,der,MeasuredChart.rankOneCap,C.child_face_unit,face] at h
  simpa only [GermPair.Node.exitCap,MeasuredChart.oddCount,eqbc,GermPair.Node.childOddCount] using h

private theorem short_cap (A : GermPair) (x : A.Node) (Y : ℂ→ℝ) (i : ℕ) (a : ℝ)
    (short : x.childOddCount a ≤ i) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x.siteCharge Y t a ≤ x.exitCap i a := by
  filter_upwards [A.physical_unit_charges Y] with t unit
  let packet := A.Q.system.measuredPacket unit (nextCenter x.bc x.p (a:ℂ)) (x.p+1)
    (posSign (unitValue (faceLevel x.g A.cs.length 0) a))
  exact SignedInduction.cap_of_charge_le packet i _ (packet.sizeBound.trans (by exact_mod_cast short))

private theorem higher_terms (A : GermPair) (x : A.Node) {d : ℕ} (hd : 1<d)
    (c w : Fin d → ℝ) (hc : Function.Injective c) (hw : ∀ i,0<w i)
    (perm : A.cs.Perm ((Finset.univ : Finset (Fin d)).toList.map c)) (hs : ∑ i,w i=1)
    (iso : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput A.output z=0 → characteristicY c w (realInput A.input) z≠0)
    (weight : A.P.e*(2*d-1) ≤ A.P.system.chartWeight 0 A.P.e)
    (higher : ∀ i a, x.higherExit i a → i<x.childOddCount a →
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
      by_cases one : j.val=1
      · rw [one]
        apply physical_one A x hd c w hc hw perm hs iso (x.rankOne_parent_weight A hd hl weight)
        have hn := he.2.2
        rw [one] at hn
        exact fun hz => faceLevel_ne _ _ _ x.degree (rootMultiplicity_eq_zero_iff.mp hn hz)
      · by_cases small : x.childOddCount a ≤ j.val
        · exact short_cap A x Y _ _ small
        · exact higher _ _ ⟨by have := he.1; omega,hl ▸ j.isLt,he.2⟩ (lt_of_not_ge small)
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

/-- Only measured caps for reachable higher-rank exits with more odd
projected sheets than their rank remain as hypotheses. -/
theorem ray_bound_of_higher_exits (A : GermPair) (x : A.Node) {d : ℕ} (hd : 1<d)
    (c w : Fin d → ℝ) (hc : Function.Injective c) (hw : ∀ i,0<w i)
    (perm : A.cs.Perm ((Finset.univ : Finset (Fin d)).toList.map c)) (hs : ∑ i,w i=1)
    (bs : List ℂ) (hlen : bs.length=d)
    (hi : Analytic.IsolatedZero (Analytic.mixed bs (Analytic.asComplex (realInput A.input))))
    (iso : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput A.output z=0 → characteristicY c w (realInput A.input) z≠0)
    (weight : A.P.e*(2*d-1) ≤ A.P.system.chartWeight 0 A.P.e)
    (higher : ∀ y, x.Reaches y → ∀ i a, y.higherExit i a → i<y.childOddCount a →
      ∀ᶠ t : ℝ in 𝓝[>] 0, y.siteCharge (characteristicY c w (realInput A.input)) t a ≤ y.exitCap i a) :
    let Y := characteristicY c w (realInput A.input)
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∑ z ∈ A.Q.system.sliceSites x.bc x.p t, crossingCharge (A.sliceField Y t) z ≤
      (d:ℤ)-x.inputCount := by
  have hl : A.cs.length=d := by simpa [Finset.length_toList] using perm.length_eq
  simpa only [hl] using eventually_physical_ray_bound_on A x bs (hlen.trans hl.symm) hi _ capComparison
    x.Reaches .start (fun _ a hm h => h.next a hm)
    (fun y h => higher_terms A y hd c w hc hw perm hs iso weight (higher y h))

/-- A failing prepared ray has an actual reachable projected packet at
rank at least two where the signed inequality fails arbitrarily near zero. -/
theorem failed_ray_has_higher_exit (A : GermPair) (x : A.Node) {d : ℕ} (hd : 1<d)
    (c w : Fin d → ℝ) (hc : Function.Injective c) (hw : ∀ i,0<w i)
    (perm : A.cs.Perm ((Finset.univ : Finset (Fin d)).toList.map c)) (hs : ∑ i,w i=1)
    (bs : List ℂ) (hlen : bs.length=d)
    (hi : Analytic.IsolatedZero (Analytic.mixed bs (Analytic.asComplex (realInput A.input))))
    (iso : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput A.output z=0 → characteristicY c w (realInput A.input) z≠0)
    (weight : A.P.e*(2*d-1) ≤ A.P.system.chartWeight 0 A.P.e)
    (fail : ∃ᶠ t : ℝ in 𝓝[>] 0, (d:ℤ)-x.inputCount <
      ∑ z ∈ A.Q.system.sliceSites x.bc x.p t, crossingCharge (A.sliceField (characteristicY c w (realInput A.input)) t) z) :
    ∃ y, x.Reaches y ∧ ∃ i a, y.higherExit i a ∧ i<y.childOddCount a ∧
      ∃ᶠ t : ℝ in 𝓝[>] 0, y.exitCap i a < y.siteCharge (characteristicY c w (realInput A.input)) t a := by
  by_contra! none
  apply fail
  apply (ray_bound_of_higher_exits A x hd c w hc hw perm hs bs hlen hi iso weight _).mono
  · intro t ht
    exact not_lt_of_ge ht
  · intro y hy i a he ho
    simpa only [Filter.not_frequently,not_lt] using none y hy i a he ho

private theorem rootMultiplicity_le_natDegree (g : ℝ[X]) (a : ℝ) : g.rootMultiplicity a≤g.natDegree := by
  rw [←Polynomial.count_roots]
  exact (Multiset.count_le_card _ _).trans g.card_roots'

/-- At a higher obstruction the exiting derivative vanishes to order
strictly greater than twice the terminal rank. -/
theorem GermPair.Node.higher_exit_multiplicities {A : GermPair} (x : A.Node) {i : ℕ} {a : ℝ}
    (he : x.higherExit i a) (many : i<x.childOddCount a) :
    2*i < (faceLevel x.g A.cs.length i).rootMultiplicity a ∧ A.cs.length+i < x.g.natDegree := by
  obtain ⟨_,hi,hdeep,_⟩ := he
  have hp := (projected_order_sign x.g hi.le a hdeep).1
  have hb := (x.childOdd_info a).1
  have hdeg := faceLevel_degree x.g A.cs.length 0 x.degree
  have hr := rootMultiplicity_le_natDegree (faceLevel x.g A.cs.length 0) a
  omega

theorem GermPair.Node.Reaches.degree_le {A : GermPair} {x y : A.Node} (h : x.Reaches y) :
    y.g.natDegree ≤ x.g.natDegree := by
  induction h with
  | start => exact le_rfl
  | @next y h a hm ih =>
    rw [y.child_degree a hm]
    exact (rootMultiplicity_le_natDegree y.g a).trans ih

/-- At any mixed order, the branch-refined bound holds for prepared
input packets of mass at most d+2 with normalized initial Taylor weight. -/
theorem ray_bound_of_mass_add_two (A : GermPair) (x : A.Node) {d : ℕ} (hd : 1<d)
    (c w : Fin d → ℝ) (hc : Function.Injective c) (hw : ∀ i,0<w i)
    (perm : A.cs.Perm ((Finset.univ : Finset (Fin d)).toList.map c)) (hs : ∑ i,w i=1)
    (bs : List ℂ) (hlen : bs.length=d)
    (hi : Analytic.IsolatedZero (Analytic.mixed bs (Analytic.asComplex (realInput A.input))))
    (iso : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput A.output z=0 → characteristicY c w (realInput A.input) z≠0)
    (weight : A.P.e*(2*d-1) ≤ A.P.system.chartWeight 0 A.P.e) (hm : x.g.natDegree≤d+2) :
    let Y := characteristicY c w (realInput A.input)
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∑ z ∈ A.Q.system.sliceSites x.bc x.p t, crossingCharge (A.sliceField Y t) z ≤
      (d:ℤ)-x.inputCount := by
  have hl : A.cs.length=d := by simpa [Finset.length_toList] using perm.length_eq
  apply ray_bound_of_higher_exits A x hd c w hc hw perm hs bs hlen hi iso weight
  intro y hy i a he many
  have hdeg := (y.higher_exit_multiplicities he many).2
  have hydeg := hy.degree_le
  have hi := he.1
  omega

theorem sector_bound_of_higher_exits (A : GermPair) {d : ℕ} (hd : 1<d)
    (c w : Fin d → ℝ) (hc : Function.Injective c) (hw : ∀ i,0<w i)
    (perm : A.cs.Perm ((Finset.univ : Finset (Fin d)).toList.map c)) (hs : ∑ i,w i=1)
    (bs : List ℂ) (hlen : bs.length=d)
    (hi : Analytic.IsolatedZero (Analytic.mixed bs (Analytic.asComplex (realInput A.input))))
    (iso : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput A.output z=0 → characteristicY c w (realInput A.input) z≠0)
    (weight : A.P.e*(2*d-1) ≤ A.P.system.chartWeight 0 A.P.e) (hm : A.cs.length<A.axisMass)
    (higher : ∀ y, (A.axisNode hm).Reaches y → ∀ i a, y.higherExit i a → i<y.childOddCount a →
      ∀ᶠ t : ℝ in 𝓝[>] 0, y.siteCharge (characteristicY c w (realInput A.input)) t a ≤ y.exitCap i a) :
    ∃ R : ℝ, 0<R ∧ ∀ δ : ℝ, 0<δ → δ≤R → ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      Analytic.chartCharge (fun v : ℝ =>
        let z : ℂ := ⟨ρ,ρ*v⟩
        (⟨realInput A.output z, characteristicY c w (realInput A.input) z⟩:ℂ)) δ ≤
        (d:ℤ)-(A.axisRealCount:ℤ) := by
  let Y := characteristicY c w (realInput A.input)
  obtain ⟨R,hR,hcharge⟩ := axis_sector_charge A hm Y
  refine ⟨R,hR,fun δ hδ hδ' => ?_⟩
  apply eventually_of_power A.P.positive
  filter_upwards [hcharge δ hδ hδ',ray_bound_of_higher_exits A (A.axisNode hm) hd c w hc hw perm hs
      bs hlen hi iso weight higher] with t h bound
  exact h.le.trans bound

/-- A failing order-three ray exhibits a nonzero input-face value whose
first derivative has a root of order at least five. Above that site at
least three distinct odd real projected sheets violate the signed rank-two
cap arbitrarily close to the origin. -/
theorem failed_order_three_ray_has_quintuple_critical_point (A : GermPair) (x : A.Node)
    (c w : Fin 3 → ℝ) (hc : Function.Injective c) (hw : ∀ i,0<w i)
    (perm : A.cs.Perm ((Finset.univ : Finset (Fin 3)).toList.map c)) (hs : ∑ i,w i=1)
    (bs : List ℂ) (hlen : bs.length=3)
    (hi : Analytic.IsolatedZero (Analytic.mixed bs (Analytic.asComplex (realInput A.input))))
    (iso : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput A.output z=0 → characteristicY c w (realInput A.input) z≠0)
    (weight : A.P.e*5 ≤ A.P.system.chartWeight 0 A.P.e)
    (fail : ∃ᶠ t : ℝ in 𝓝[>] 0, (3:ℤ)-x.inputCount <
      ∑ z ∈ A.Q.system.sliceSites x.bc x.p t, crossingCharge (A.sliceField (characteristicY c w (realInput A.input)) t) z) :
    ∃ y, x.Reaches y ∧ ∃ a : ℝ, y.g.eval a≠0 ∧ 5≤y.g.derivative.rootMultiplicity a ∧
      3≤y.childOddCount a ∧ 6≤y.g.natDegree ∧
      ∃ᶠ t : ℝ in 𝓝[>] 0, y.exitCap 2 a < y.siteCharge (characteristicY c w (realInput A.input)) t a := by
  have hl : A.cs.length=3 := by simpa [Finset.length_toList] using perm.length_eq
  obtain ⟨y,hy,i,a,he,hm,hbad⟩ := failed_ray_has_higher_exit A x (by decide) c w hc hw perm hs
    bs hlen hi iso weight fail
  obtain ⟨hord,hdeg⟩ := y.higher_exit_multiplicities he hm
  obtain ⟨h2,h3,_,hroot⟩ := he
  have eq : i=2 := by omega
  subst i
  have hn : y.g≠0 := fun hz => by have := y.degree; simp [hz] at this
  have hg : y.g.rootMultiplicity a=0 := by simpa [faceLevel,hl] using hroot
  have hcrit : 4<y.g.derivative.rootMultiplicity a := by simpa [faceLevel,hl] using hord
  exact ⟨y,hy,a,fun hz => hn (rootMultiplicity_eq_zero_iff.mp hg hz),hcrit,hm,by omega,hbad⟩

end MixedLoewner.PuiseuxSheets
