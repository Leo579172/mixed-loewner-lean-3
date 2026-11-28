import MixedLoewner.TerminalWaveRankOne
import MixedLoewner.SmallTerminalRay

/-! At order two every positive-rank terminal is rank one. Three input
sheets already force the parent weight required by the fitted-wave theorem.
Consequently every high prepared tangent, of any mass, satisfies the
branch-refined charge estimate. -/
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

private theorem orderTwo_positive (A : GermPair) (x : A.Node)
    (c w : Fin 2 → ℝ) (hc : Function.Injective c) (hw : ∀ i,0<w i)
    (perm : A.cs.Perm ((Finset.univ : Finset (Fin 2)).toList.map c)) (hs : ∑ i,w i=1)
    (iso : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput A.output z=0 → characteristicY c w (realInput A.input) z≠0)
    (a : ℝ) (nz : x.g.eval a≠0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ packet : SignedInduction.Packet,
      packet.charge=x.charge (A.Q.system.sliceWeight t (A.sliceField (characteristicY c w (realInput A.input)) t)) a ∧
      packet.rightSign=posSign (unitValue (faceLevel x.g A.cs.length 0) a) ∧
      (faceLevel x.g A.cs.length 0).rootMultiplicity a%2=packet.arcs%2 ∧
      capComparison.assigned packet 1 (posSign (x.g.eval a)) := by
  let C := projectChart A x
  let D := C.child a
  let U := realInput A.input
  let Y := characteristicY c w U
  let K := A.P.system.chartWeight x.bc x.p
  have hl : A.cs.length=2 := by simpa [Finset.length_toList] using perm.length_eq
  have eD : D.P.e=A.P.e := A.common.symm
  have weight : A.P.e+2*x.p≤K := by
    have mass : 3≤(A.P.system.contactPacket x.bc x.p).card := by
      change 2<(A.P.system.contactPacket (fun j => (x.b j:ℂ)) x.p).card
      simpa only [hl] using x.mass
    have hh := A.P.system.packet_weight_le x.bc x.p 3 mass
    dsimp [K]
    have := x.beyond
    omega
  obtain ⟨g,hg,_,rows⟩ := A.P.real_rows A.analyticInput A.realInputGerm x.b x.beyond x.tangent
  have eg : g=x.g := Polynomial.map_injective ofRealHom ofRealHom.injective (hg.trans x.inputFace.symm)
  subst g
  obtain ⟨G,hG,carry,init⟩ := rows [] (Nat.zero_le _) a
  have init' : G (0,a)=x.g.eval a := by simpa using init
  have carry' : Carries (realCenter x.b x.p) D.P.e x.p
      (D.P.e*(2-1)+(K-(A.P.e+2*x.p))+2*x.p) a U G := by
    rw [eD,show A.P.e*(2-1)+(K-(A.P.e+2*x.p))+2*x.p=K by omega]
    simpa [U,K,directions] using carry
  have hU : AnalyticAt ℝ U 0 := by
    have emb : AnalyticAt ℝ (fun z : ℂ => ((z.re:ℂ),(z.im:ℂ))) 0 :=
      ((ofRealCLM.analyticAt _).comp (reCLM.analyticAt _)).prod ((ofRealCLM.analyticAt _).comp (imCLM.analyticAt _))
    exact (reCLM.analyticAt _).comp ((A.analyticInput.restrictScalars (𝕜:=ℝ)).comp_of_eq emb (by simp))
  have proj : characteristicH c U =ᶠ[𝓝 0] realInput D.F := by
    have hh := directions_perm hU (perm.map transDirection)
    apply EventuallyEq.trans _ A.projection
    simpa only [List.map_map,Function.comp_def] using hh.symm
  have decision := D.terminal_rankOne_measure (d:=2) (by decide) (eD ▸ x.beyond)
    (show x.p<D.p from Nat.lt_succ_self _) x.b (fun j h => x.tangent j (eD ▸ h))
    (fun j hj => by change nextCenter x.b x.p a j=x.b j; simp [nextCenter,hj.ne])
    (a:=a) (by change nextCenter x.b x.p a x.p=a; simp [nextCenter])
    c w hc hw hs U hU proj hG carry' (by simpa [init'] using nz) iso
  have face : C.face=faceLevel x.g A.cs.length 0 := by
    apply Polynomial.map_injective ofRealHom ofRealHom.injective
    exact C.face_map.trans (by simpa only [faceLevel,Nat.sub_zero] using x.projectedFace.symm)
  have eqfield (t : ℝ) : D.field Y t=A.sliceField Y t := by
    unfold MeasuredChart.field GermPair.sliceField
    rw [eD]
    rfl
  have eqbc : D.bc=nextCenter x.bc x.p (a:ℂ) := nextCenter_coe x.b x.p a
  filter_upwards [decision,D.unit_charges Y] with t bound unit
  let packet := D.packet t Y unit
  refine ⟨packet,?_,?_,?_,?_⟩
  · change D.measure Y t=_
    simp only [MeasuredChart.measure,eqfield,eqbc]
    rfl
  · change posSign (C.child a).face.leadingCoeff=_
    rw [C.child_face_unit,face]
  · exact (face ▸ C.child_arc_parity a).symm
  · change D.measure Y t ≤ D.rankOneCap (posSign (x.g.eval a))
    simpa only [show 2-2=0 by decide,iteratedDeriv_zero,init'] using bound

private theorem orderTwo_terms (A : GermPair) (x : A.Node)
    (c w : Fin 2 → ℝ) (hc : Function.Injective c) (hw : ∀ i,0<w i)
    (perm : A.cs.Perm ((Finset.univ : Finset (Fin 2)).toList.map c)) (hs : ∑ i,w i=1)
    (iso : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput A.output z=0 → characteristicY c w (realInput A.input) z≠0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, FaceTerminals capComparison x.g A.cs.length
      (x.charge (A.Q.system.sliceWeight t (A.sliceField (characteristicY c w (realInput A.input)) t))) := by
  let r := faceLevel x.g A.cs.length 0
  let s := faceLevel x.g A.cs.length 1
  let Y := characteristicY c w (realInput A.input)
  let W t := A.Q.system.sliceWeight t (A.sliceField Y t)
  have hl : A.cs.length=2 := by simpa [Finset.length_toList] using perm.length_eq
  have one (a : ℝ) : ∀ᶠ t : ℝ in 𝓝[>] 0, s.rootMultiplicity a=0 →
      x.charge (W t) a = ChartAssembly.alternating (r.rootMultiplicity a)
        (posSign (unitValue r a)) (posSign (s.eval a)) := by
    by_cases hn : s.rootMultiplicity a=0
    · have he : s.eval a ≠ 0 := fun hh => faceLevel_ne _ _ _ x.degree (rootMultiplicity_eq_zero_iff.mp hn hh)
      exact (x.all_zero_exit A (by decide) c w perm hs a he).mono fun _ ht _ => ht
    · exact Eventually.of_forall fun _ h => (hn h).elim
  have two (a : ℝ) : ∀ᶠ t : ℝ in 𝓝[>] 0, x.g.eval a≠0 → ∃ p : SignedInduction.Packet,
      p.charge=x.charge (W t) a ∧ p.rightSign=posSign (unitValue r a) ∧
      r.rootMultiplicity a%2=p.arcs%2 ∧ capComparison.assigned p 1 (posSign (x.g.eval a)) := by
    by_cases nz : x.g.eval a≠0
    · exact (orderTwo_positive A x c w hc hw perm hs iso a nz).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (nz h).elim
  filter_upwards [(Filter.eventually_all_finset r.roots.toFinset).mpr (fun a _ => one a),
      (Filter.eventually_all_finset s.roots.toFinset).mpr (fun a _ => two a)] with t hzero hpos
  constructor
  · intro a hr he
    have ha : a∈r.roots.toFinset := by
      change 0<r.rootMultiplicity a at hr
      simpa only [Multiset.mem_toFinset,←Multiset.count_pos,Polynomial.count_roots] using hr
    exact ⟨_,rfl,hzero a ha he⟩
  · intro i hi hid a hdeep hnext
    have ei : i=1 := by omega
    subst i
    have ha : a∈s.roots.toFinset := by
      change 1<s.rootMultiplicity a at hdeep
      simpa only [Multiset.mem_toFinset,←Multiset.count_pos,Polynomial.count_roots] using (Nat.zero_lt_one.trans hdeep)
    have ef : faceLevel x.g A.cs.length (1+1)=x.g := by simp [faceLevel,hl]
    rw [ef] at hnext ⊢
    have hn : x.g≠0 := fun hz => by have := x.degree; simp [hz] at this
    exact hpos a ha (fun hz => hn (rootMultiplicity_eq_zero_iff.mp hnext hz))

theorem ray_bound_order_two (A : GermPair) (x : A.Node)
    (c w : Fin 2 → ℝ) (hc : Function.Injective c) (hw : ∀ i,0<w i)
    (perm : A.cs.Perm ((Finset.univ : Finset (Fin 2)).toList.map c)) (hs : ∑ i,w i=1)
    (bs : List ℂ) (hlen : bs.length=2)
    (hi : Analytic.IsolatedZero (Analytic.mixed bs (Analytic.asComplex (realInput A.input))))
    (iso : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput A.output z=0 → characteristicY c w (realInput A.input) z≠0) :
    let Y := characteristicY c w (realInput A.input)
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∑ z ∈ A.Q.system.sliceSites x.bc x.p t, crossingCharge (A.sliceField Y t) z ≤
      (2:ℤ)-x.inputCount := by
  have hl : A.cs.length=2 := by simpa [Finset.length_toList] using perm.length_eq
  simpa only [hl] using eventually_physical_ray_bound A x bs (hlen.trans hl.symm) hi _ capComparison
    (fun y => orderTwo_terms A y c w hc hw perm hs iso)

theorem sector_bound_order_two (A : GermPair)
    (c w : Fin 2 → ℝ) (hc : Function.Injective c) (hw : ∀ i,0<w i)
    (perm : A.cs.Perm ((Finset.univ : Finset (Fin 2)).toList.map c)) (hs : ∑ i,w i=1)
    (bs : List ℂ) (hlen : bs.length=2)
    (hi : Analytic.IsolatedZero (Analytic.mixed bs (Analytic.asComplex (realInput A.input))))
    (iso : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput A.output z=0 → characteristicY c w (realInput A.input) z≠0)
    (hm : 2<A.axisMass) :
    ∃ R : ℝ, 0<R ∧ ∀ δ : ℝ, 0<δ → δ≤R → ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      Analytic.chartCharge (fun v : ℝ =>
        let z : ℂ := ⟨ρ,ρ*v⟩
        (⟨realInput A.output z, characteristicY c w (realInput A.input) z⟩:ℂ)) δ ≤
        (2:ℤ)-(A.axisRealCount:ℤ) := by
  let Y := characteristicY c w (realInput A.input)
  have hl : A.cs.length=2 := by simpa [Finset.length_toList] using perm.length_eq
  have high : A.cs.length<A.axisMass := hl ▸ hm
  let x := A.axisNode high
  obtain ⟨R,hR,hcharge⟩ := axis_sector_charge A high Y
  refine ⟨R,hR,fun δ hδ hδ' => ?_⟩
  apply eventually_of_power A.P.positive
  filter_upwards [hcharge δ hδ hδ',ray_bound_order_two A x c w hc hw perm hs bs hlen hi iso] with t h hle
  exact h.le.trans hle

end MixedLoewner.PuiseuxSheets
