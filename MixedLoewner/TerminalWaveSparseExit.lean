import MixedLoewner.TerminalWaveHigherExit
import MixedLoewner.TerminalWaveFirstSplit
import MixedLoewner.TerminalWaveRawFirst

/-! All positive ranks close for small measured packets using the raw fitted
first comparison at every descendant and the exact primitive identity at
the first proper split. -/
noncomputable section
open Complex Filter Polynomial Finset Classical
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets
open Characteristic PolynomialSites Crossings
private def projectChart (A : GermPair) (x : A.Node) : MeasuredChart where
  F := A.output
  P := A.Q
  realGerm := A.realOutputGerm
  b := x.b
  p := x.p
  positive := lt_of_le_of_lt A.P.positive x.beyond
  tangent := x.tangent 0 (Nat.zero_le _)


theorem GermPair.Node.physical_cap_at_most_rank_add_two (A : GermPair) (x : A.Node) {d : ℕ} (_hd : 1<d)
    (c w : Fin d → ℝ) (hc : Function.Injective c) (hw : ∀ i,0<w i)
    (perm : A.cs.Perm ((Finset.univ : Finset (Fin d)).toList.map c)) (hs : ∑ i,w i=1)
    (iso : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput A.output z=0 → characteristicY c w (realInput A.input) z≠0)
    (weight : A.P.e*(d-1)+d*x.p ≤ A.P.system.chartWeight x.bc x.p)
    (i : Fin d) (rankpos : 0 < i.val) (a : ℝ) (nz : (faceLevel x.g A.cs.length (i.val+1)).eval a≠0)
    (small : x.childOddCount a ≤ i.val+2) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x.siteCharge (characteristicY c w (realInput A.input)) t a ≤ x.exitCap i.val a := by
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
  have der : iteratedDeriv (d-1-i.val) (fun u=>G (0,u)) a = (faceLevel x.g A.cs.length (i.val+1)).eval a := by
    rw [g0,iterated_polynomial_eval,hl,faceLevel,show d-1-i.val=d-(i.val+1) by omega]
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
  have face : C.face=faceLevel x.g A.cs.length 0 := by
    apply Polynomial.map_injective ofRealHom ofRealHom.injective
    exact C.face_map.trans (by simpa only [faceLevel,Nat.sub_zero] using x.projectedFace.symm)
  have eqfield (t : ℝ) : D.field Y t=A.sliceField Y t := by
    unfold MeasuredChart.field GermPair.sliceField
    rw [eD]
    rfl
  have eqbc : D.bc=nextCenter x.bc x.p (a:ℂ) := nextCenter_coe x.b x.p a

  have counts : D.oddCount=x.childOddCount a := by
    simp only [MeasuredChart.oddCount,GermPair.Node.childOddCount,eqbc]
    rfl
  let sign := posSign (iteratedDeriv (d-1-i.val) (fun u=>G (0,u)) a)
  have decision := D.cap_at_most_rank_add_two i.val rankpos sign Y (counts ▸ small) (by
    intro E reached _
    obtain ⟨ee,ef,le,pfx⟩ := MeasuredChart.descendant_center_data reached
    have ep : E.P.e=A.P.e := ee.trans eD
    apply E.terminal_raw_first_comparison i (ep ▸ x.beyond) ((show x.p<D.p from Nat.lt_succ_self _).trans_le le)
      x.b (fun j hj => x.tangent j (ep ▸ hj))
      (fun j hj => (pfx j (show j<D.p from hj.trans (Nat.lt_succ_self _))).trans
        (show nextCenter x.b x.p a j=x.b j by simp [nextCenter,hj.ne]))
      ((pfx x.p (Nat.lt_succ_self _)).trans (show nextCenter x.b x.p a x.p=a by simp [nextCenter]))
      c w hc hw hs U hU (ef ▸ proj) hG (ee ▸ carry') (der.trans_ne nz) (ef ▸ iso))
  filter_upwards [decision] with t h
  have measure : D.measure Y t=x.siteCharge Y t a := by
    simp only [MeasuredChart.measure,eqfield,eqbc]
    rfl
  rw [measure,counts,show posSign D.face.leadingCoeff=posSign (unitValue (faceLevel x.g A.cs.length 0) a) by
    change posSign (C.child a).face.leadingCoeff=_
    rw [C.child_face_unit,face]] at h
  simpa only [sign,der,GermPair.Node.exitCap] using h

theorem sector_bound_of_mass_add_four (A : GermPair) {d : ℕ} (hd : 1<d)
    (c w : Fin d → ℝ) (hc : Function.Injective c) (hw : ∀ i,0<w i)
    (perm : A.cs.Perm ((Finset.univ : Finset (Fin d)).toList.map c)) (hs : ∑ i,w i=1)
    (bs : List ℂ) (hlen : bs.length=d)
    (hi : Analytic.IsolatedZero (Analytic.mixed bs (Analytic.asComplex (realInput A.input))))
    (iso : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput A.output z=0 → characteristicY c w (realInput A.input) z≠0)
    (weight : A.P.e*(2*d-1) ≤ A.P.system.chartWeight 0 A.P.e) (hm : A.cs.length<A.axisMass)
    (upper : A.axisMass≤d+4) :
    ∃ R : ℝ, 0<R ∧ ∀ δ : ℝ, 0<δ → δ≤R → ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      Analytic.chartCharge (fun v : ℝ =>
        let z : ℂ := ⟨ρ,ρ*v⟩
        (⟨realInput A.output z, characteristicY c w (realInput A.input) z⟩:ℂ)) δ ≤
        (d:ℤ)-(A.axisRealCount:ℤ) := by
  have hl : A.cs.length=d := by simpa [Finset.length_toList] using perm.length_eq
  apply sector_bound_of_higher_exits A hd c w hc hw perm hs bs hlen hi iso weight hm
  intro y hy i a he _
  have top : (A.axisNode hm).g.natDegree=A.axisMass := by
    rw [GermPair.Node.degree_eq_mass]
    change (A.P.system.contactPacket (fun j => (((0:ℕ→ℝ) j):ℂ)) (A.P.e+1)).card=_
    simp [GermPair.axisMass]; rfl
  have deg := hy.degree_le
  obtain ⟨lower,high,deep,next⟩ := he
  have face := faceLevel_degree y.g A.cs.length 0 y.degree
  have bound := (y.childOdd_info a).1
  have bound' : (faceLevel y.g A.cs.length 0).rootMultiplicity a≤(faceLevel y.g A.cs.length 0).natDegree := by
    rw [←Polynomial.count_roots]
    exact (Multiset.count_le_card _ _).trans (Polynomial.card_roots' _)
  apply y.physical_cap_at_most_rank_add_two A hd c w hc hw perm hs iso (y.rankOne_parent_weight A hd hl weight)
    ⟨i,hl ▸ high⟩ (by change 0 < i; omega) a (fun h => faceLevel_ne _ _ _ y.degree (rootMultiplicity_eq_zero_iff.mp next h))
  change y.childOddCount a ≤ i+2
  omega

theorem failed_order_three_ray_has_sevenfold_critical_point (A : GermPair) (x : A.Node)
    (c w : Fin 3 → ℝ) (hc : Function.Injective c) (hw : ∀ i,0<w i)
    (perm : A.cs.Perm ((Finset.univ : Finset (Fin 3)).toList.map c)) (hs : ∑ i,w i=1)
    (bs : List ℂ) (hlen : bs.length=3)
    (hi : Analytic.IsolatedZero (Analytic.mixed bs (Analytic.asComplex (realInput A.input))))
    (iso : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput A.output z=0 → characteristicY c w (realInput A.input) z≠0)
    (weight : A.P.e*5 ≤ A.P.system.chartWeight 0 A.P.e)
    (fail : ∃ᶠ t : ℝ in 𝓝[>] 0, (3:ℤ)-x.inputCount <
      ∑ z ∈ A.Q.system.sliceSites x.bc x.p t, crossingCharge (A.sliceField (characteristicY c w (realInput A.input)) t) z) :
    ∃ y, x.Reaches y ∧ ∃ a : ℝ, y.g.eval a≠0 ∧ 7≤y.g.derivative.rootMultiplicity a ∧
      5≤y.childOddCount a ∧ 8≤y.g.natDegree ∧
      ∃ᶠ t : ℝ in 𝓝[>] 0, y.exitCap 2 a < y.siteCharge (characteristicY c w (realInput A.input)) t a := by
  have hl : A.cs.length=3 := by simpa [Finset.length_toList] using perm.length_eq
  obtain ⟨y,hy,i,a,he,hm,hbad⟩ := failed_ray_has_higher_exit A x (by decide) c w hc hw perm hs
    bs hlen hi iso weight fail
  have e2 : i=2 := by have l := he.1; have h := he.2.1; omega
  subst i
  have nonroot : (faceLevel y.g A.cs.length (2+1)).eval a≠0 :=
    fun h => faceLevel_ne _ _ _ y.degree (rootMultiplicity_eq_zero_iff.mp he.2.2.2 h)
  have five : 5≤y.childOddCount a := by
    by_contra! short
    have cap := y.physical_cap_at_most_rank_add_two A (by decide) c w hc hw perm hs iso
      (y.rankOne_parent_weight A (by decide) hl weight) ⟨2,by decide⟩ (by decide) a nonroot (by change _≤2+2; omega)
    exact hbad (cap.mono fun _ hh => not_lt_of_ge hh)
  have proj := (projected_order_sign y.g he.2.1.le a he.2.2.1).1
  have bound := (y.childOdd_info a).1
  have crit : 7≤y.g.derivative.rootMultiplicity a := by
    change _= (faceLevel y.g A.cs.length 2).rootMultiplicity a-2 at proj
    have deriv : faceLevel y.g A.cs.length 2=y.g.derivative := by simp [faceLevel,hl]
    rw [deriv] at proj
    omega
  have realcrit : y.g.derivative.rootMultiplicity a≤y.g.derivative.natDegree := by
    rw [←Polynomial.count_roots]
    exact (Multiset.count_le_card _ _).trans y.g.derivative.card_roots'
  have degree := faceLevel_degree y.g A.cs.length 2 y.degree
  simp [hl,faceLevel] at degree
  exact ⟨y,hy,a,by simpa [faceLevel,hl] using nonroot,crit,five,by omega,hbad⟩

end MixedLoewner.PuiseuxSheets
