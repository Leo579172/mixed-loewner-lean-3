import MixedLoewner.SingleCompanion
import MixedLoewner.SpatialZeroExit
import MixedLoewner.Shear

/-! # The rank-zero exits at arbitrary mixed order -/
noncomputable section
open Complex Filter Set Polynomial Finset
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets
open Characteristic PolynomialSites

private theorem companion_chart {e p K : ℕ} (he : 0<e) (hp : e<p) (hk : e≤K)
    {B speed : ℝ→ℝ} (hs : AnalyticAt ℝ speed 0) (hs0 : speed 0=0)
    (hB : ∀ t, HasDerivAt B ((e:ℝ)*t^(e-1)*speed t) t)
    {F : ℂ→ℝ} {G : ℝ×ℝ→ℝ} {v c : ℝ} (hG : AnalyticAt ℝ G (0,v))
    (hf : ∀ᶠ z : ℝ×ℝ in 𝓝 (0,v), AnalyticAt ℝ F (polyChart B e p z))
    (carry : Carries B e p K v F G) :
    let Z := singleCompanion e p K c speed G
    AnalyticAt ℝ Z (0,v) ∧ Z (0,v) = ((K:ℝ)/e)*G (0,v) ∧
    ∀ᶠ z : ℝ×ℝ in 𝓝 (0,v), 0<z.1 →
      let u := polyChart B e p z
      fderiv ℝ F u (transDirection c)=0 → fderiv ℝ F u 1=z.1^(K-e)*Z z := by
  intro Z
  have dn : AnalyticAt ℝ (singleDen e p c speed) (0,v) :=
    analyticAt_const.add (analyticAt_const.mul ((analyticAt_const.mul (hs.comp_of_eq analyticAt_fst rfl)).add
      ((analyticAt_const.mul (analyticAt_fst.pow _)).mul analyticAt_snd)))
  have d0 : singleDen e p c speed (0,v)=e := by simp [singleDen,hs0,zero_pow (by omega : p-e≠0)]
  have Re : (e:ℝ)≠0 := by exact_mod_cast he.ne'
  have rd : AnalyticAt ℝ (radial G) (0,v) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1,0):ℝ×ℝ)).analyticAt _).comp hG.fderiv
  refine ⟨((analyticAt_const.mul hG).add (analyticAt_fst.mul rd)).div dn (d0.trans_ne Re),?_,?_⟩
  · change ((K:ℝ)*G (0,v)+0*radial G (0,v))/singleDen e p c speed (0,v)=_
    rw [d0]; ring
  · filter_upwards [hf,eventually_eventually_nhds.mpr carry,hG.eventually_analyticAt,
      dn.continuousAt.eventually_ne (d0.trans_ne Re)] with z hF hv hg hd ht
    dsimp only
    intro hz
    have hpos : ∀ᶠ y : ℝ×ℝ in 𝓝 z, 0<y.1 := continuous_fst.continuousAt.tendsto.eventually (lt_mem_nhds ht)
    exact single_companion_at he hp hk ht hF.differentiableAt hg.differentiableAt (hB z.1)
      ((hv.and hpos).mono fun _ hy => hy.1 hy.2) hz hd

theorem GermPair.Node.first_companion_at (A : GermPair) (x : A.Node) {d : ℕ} (hd : 0<d)
    (c w : Fin d → ℝ) (perm : A.cs.Perm ((Finset.univ : Finset (Fin d)).toList.map c)) (hw : ∑ i,w i=1)
    (a : ℝ) :
    ∃ (K : ℕ) (Z : ℝ×ℝ → ℝ), 0<K ∧ AnalyticAt ℝ Z (0,a) ∧
      Z (0,a)=((K:ℝ)/A.P.e)*(faceLevel x.g A.cs.length 1).eval a ∧
      ∀ᶠ z : ℝ×ℝ in 𝓝 (0,a), 0<z.1 →
        let u := polyChart (realCenter x.b x.p) A.P.e x.p z
        realInput A.output u = 0 → characteristicY c w (realInput A.input) u=z.1^(K-A.P.e)*Z z := by
  classical
  let U := realInput A.input
  let e := A.P.e
  let p := x.p
  let B := realCenter x.b p
  let speed := centerSlope x.b p e
  let K := A.P.system.chartWeight x.bc p-(d-1)*p
  have hlen : A.cs.length=d := by simpa [Finset.length_toList] using perm.length_eq
  have hp : e<p := x.beyond
  have he : 0<e := A.P.positive
  have hmass : d ≤ (A.P.system.contactPacket x.bc x.p).card := hlen ▸ x.mass.le
  have hk : p ≤ K := by
    have h := A.P.system.packet_weight_le x.bc p d hmass
    have co : (d-1)*p+p = d*p := by rw [←Nat.succ_mul]; congr 1; omega
    dsimp only [K]; omega
  have hU : AnalyticAt ℝ U 0 := by
    have emb : AnalyticAt ℝ (fun z : ℂ => ((z.re:ℂ),(z.im:ℂ))) 0 :=
      ((ofRealCLM.analyticAt _).comp (reCLM.analyticAt _)).prod ((ofRealCLM.analyticAt _).comp (imCLM.analyticAt _))
    exact (reCLM.analyticAt _).comp ((A.analyticInput.restrictScalars (𝕜:=ℝ)).comp_of_eq emb (by simp))
  have ct : Tendsto (polyChart B e p) (𝓝 (0,a)) (𝓝 0) := by
    have ct : Continuous (polyChart B e p) := by unfold polyChart B realCenter; fun_prop
    have at0 : B 0=0 := by
      obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero (he.trans hp).ne'
      simp [B,realCenter,eq,Finset.sum_range_succ',pow_succ,x.tangent 0 (Nat.zero_le _)]
    simpa [polyChart,at0,zero_pow he.ne',zero_pow (he.trans hp).ne'] using (ct.continuousAt (x:=(0,a))).tendsto
  obtain ⟨g,hg,_,rows⟩ := A.P.real_rows A.analyticInput A.realInputGerm x.b x.beyond x.tangent
  have eG : g=x.g := Polynomial.map_injective ofRealHom ofRealHom.injective (hg.trans x.inputFace.symm)
  subst g
  let dirs (i : Fin d) := (Finset.univ.erase i).toList.map c
  have lens (i : Fin d) : (dirs i).length=d-1 := by simp [dirs,Finset.length_toList,Finset.card_erase_of_mem]
  have profile (i : Fin d) := rows (dirs i) (by rw [lens,←hlen]; exact (Nat.sub_le _ _).trans x.degree.le) a
  choose G han carries initials using profile
  let Z (i : Fin d) := singleCompanion e p K (c i) speed (G i)
  have hinput := ct.eventually hU.eventually_analyticAt
  have hg' (i : Fin d) : Carries B e p K a (cofactor c i U) (G i) := by
    simpa only [K,lens,dirs,List.map_map,Function.comp_def,cofactor] using carries i
  have comp (i : Fin d) := companion_chart he hp (hp.le.trans hk) (centerSlope_analytic x.b p e)
    (centerSlope_zero p e x.tangent) (realCenter_deriv p e he x.tangent) (c:=c i) (han i)
    (hinput.mono fun z hh => cofactor_analyticAt c i hh) (hg' i)
  refine ⟨K,(fun z => ∑ i,w i*Z i z),(he.trans hp).trans_le hk,?_,?_,?_⟩
  · exact Finset.analyticAt_sum _ fun i _ => analyticAt_const.mul (comp i).1
  · have hi (i : Fin d) : Z i (0,a) = ((K:ℝ)/e)*(faceLevel x.g A.cs.length 1).eval a := by
      rw [show Z i (0,a)=((K:ℝ)/e)*G i (0,a) from (comp i).2.1, initials i,lens,faceLevel,hlen]
    simp only [hi,←Finset.sum_mul,hw,one_mul,e]
  · filter_upwards [eventually_all.mpr (fun i => (comp i).2.2),hinput,ct.eventually A.projection] with z zcomp hU hproj ht
    dsimp only
    intro hz
    have equalH : characteristicH c U (polyChart B e p z)=realInput A.output (polyChart B e p z) := by
      have hperm := (directions_perm hU (perm.map transDirection)).self_of_nhds
      change directions (Finset.univ.toList.map (fun i => transDirection (c i))) U _ = _
      simpa only [List.map_map,Function.comp_def] using hperm.symm.trans hproj
    change (∑ i,w i*fderiv ℝ (cofactor c i U) (polyChart B e p z) 1)=_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [zcomp i ht ((cofactor_characteristic_equation c i hU).trans (equalH.trans hz))]
    ring

theorem GermPair.Node.all_zero_exit (A : GermPair) (x : A.Node) {d : ℕ} (hd : 0<d)
    (c w : Fin d → ℝ) (perm : A.cs.Perm ((Finset.univ : Finset (Fin d)).toList.map c))
    (hw : ∑ i,w i=1) (a : ℝ) (hn : (faceLevel x.g A.cs.length 1).eval a≠0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x.charge (A.Q.system.sliceWeight t (A.sliceField (characteristicY c w (realInput A.input)) t)) a =
      ChartAssembly.alternating ((faceLevel x.g A.cs.length 0).rootMultiplicity a)
        (posSign (unitValue (faceLevel x.g A.cs.length 0) a)) (posSign ((faceLevel x.g A.cs.length 1).eval a)) := by
  obtain ⟨K,Z,hk,az,hval,fit⟩ := x.first_companion_at A hd c w perm hw a
  have coeff : 0<(K:ℝ)/A.P.e := div_pos (by exact_mod_cast hk) (by exact_mod_cast A.P.positive)
  have hz : Z (0,a)≠0 := hval ▸ mul_ne_zero coeff.ne' hn
  filter_upwards [x.spatial_zero_terminal A _ a Z _ az hz fit] with t ht
  simpa [hval,posSign,mul_pos_iff_of_pos_left coeff] using ht _ rfl

end MixedLoewner.PuiseuxSheets
