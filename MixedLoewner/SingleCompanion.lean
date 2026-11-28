import MixedLoewner.GeometricRay
import MixedLoewner.AngularRecenter

/-! # The companion for one characteristic on a true input sheet face -/
noncomputable section
open Complex Filter Polynomial Set
open scoped Topology
namespace MixedLoewner.PuiseuxSheets
open MixedLoewner.Characteristic

private lemma euler_power (k : ℕ) (t : ℝ) : t*((k:ℝ)*t^(k-1))=k*t^k := by
  cases k with
  | zero => simp
  | succ k => simp [pow_succ]; ring

def singleDen (e p : ℕ) (c : ℝ) (speed : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (e:ℝ)+c*((e:ℝ)*speed z.1+(p:ℝ)*z.1^(p-e)*z.2)

def singleCompanion (e p K : ℕ) (c : ℝ) (speed : ℝ → ℝ) (G : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  ((K:ℝ)*G z+z.1*radial G z)/singleDen e p c speed z

/-- Radial differentiation at a projected zero determines the true X derivative
without any division by the transverse variable or by the companion. -/
theorem single_companion_at {e p K : ℕ} (_he : 0<e) (hp : e<p) (hk : e≤K)
    {b speed : ℝ → ℝ} {t v c : ℝ} (ht : 0<t) {F : ℂ → ℝ} {G : ℝ × ℝ → ℝ}
    (hF : DifferentiableAt ℝ F (polyChart b e p (t,v))) (hG : DifferentiableAt ℝ G (t,v))
    (hB : HasDerivAt b ((e:ℝ)*t^(e-1)*speed t) t)
    (carry : (fun z => F (polyChart b e p z)) =ᶠ[𝓝 (t,v)] fun z => z.1^K*G z)
    (hz : fderiv ℝ F (polyChart b e p (t,v)) (transDirection c) = 0)
    (hd : singleDen e p c speed (t,v) ≠ 0) :
    fderiv ℝ F (polyChart b e p (t,v)) 1 = t^(K-e)*singleCompanion e p K c speed G (t,v) := by
  let D := fderiv ℝ F (polyChart b e p (t,v))
  have hdir : D I = c*D 1 := by
    have hd' : transDirection c = (-c) • (1:ℂ) + I := by simp [transDirection,Complex.real_smul]
    change D (transDirection c)=0 at hz
    rw [hd',map_add,map_smul,smul_eq_mul] at hz
    linarith
  have path : HasDerivAt (fun y : ℝ => polyChart b e p (y,v))
      (((e:ℝ)*t^(e-1)) • (1:ℂ) +
       ((e:ℝ)*t^(e-1)*speed t + (p:ℝ)*t^(p-1)*v) • I) t :=
    ((hasDerivAt_pow e t).smul_const (1:ℂ)).add ((hB.add ((hasDerivAt_pow p t).mul_const v)).smul_const I)
  have cg := hG.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id _).prodMk (hasDerivAt_const _ v))
  have hcmp : (fun y => F (polyChart b e p (y,v))) =ᶠ[𝓝 t] fun y => y^K*G (y,v) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually carry
  have eq' := (hF.hasFDerivAt.comp_hasDerivAt t path).unique (((hasDerivAt_pow K t).mul cg).congr_of_eventuallyEq hcmp)
  change D (_ • (1:ℂ)+_ • I) = _ at eq'
  simp only [map_add,map_smul,smul_eq_mul,hdir,Function.comp_apply,id_eq] at eq'
  have ep : t^e*t^(p-e)=t^p := by rw [←pow_add]; congr 1; omega
  have ek : t^e*t^(K-e)=t^K := by rw [←pow_add]; congr 1; omega
  have full : t^e*(D 1*singleDen e p c speed (t,v)) = t^K*((K:ℝ)*G (t,v)+t*radial G (t,v)) := by
    unfold singleDen radial
    dsimp only [Prod.fst,Prod.snd]
    linear_combination t*eq' - D 1*euler_power e t - (c*speed t*D 1)*euler_power e t -
      (c*v*D 1)*euler_power p t + G (t,v)*euler_power K t + c*(p:ℝ)*v*D 1*ep
  unfold singleCompanion
  change D 1 = t^(K-e)*(_/singleDen e p c speed (t,v))
  rw [←mul_div_assoc,eq_div_iff hd]
  apply mul_left_cancel₀ (pow_ne_zero e ht.ne')
  rw [full,←mul_assoc,ek]

/-- Actual analytic input profile at the node, with exact Cartesian pullback. -/
theorem GermPair.Node.input_profile (A : GermPair) (x : A.Node) :
    let G := A.P.system.realProfile A.P.unit x.b x.p
    ∀ a : ℝ, AnalyticAt ℝ G (0,a) ∧ G (0,a)=x.g.eval a ∧
      Carries (realCenter x.b x.p) A.P.e x.p (A.P.system.chartWeight x.bc x.p) a (realInput A.input) G := by
  intro G a
  have ha := ramified_unit_chart A.P.roots A.P.analytic A.P.factorization A.P.analyticUnit A.P.nonzeroUnit
    x.bc (A.P.positive.trans x.beyond) (by simp [GermPair.Node.bc,x.tangent 0 (Nat.zero_le _)]) (a:ℂ)
  have emb : AnalyticAt ℝ embedPair (0,a) :=
    ((ofRealCLM.analyticAt _).comp analyticAt_fst).prod ((ofRealCLM.analyticAt _).comp analyticAt_snd)
  have h0 : embedPair (0,a)=(0,(a:ℂ)) := by simp [embedPair]
  have ag := (ha.2.1.restrictScalars (𝕜:=ℝ)).comp_of_eq emb h0
  have near := (h0 ▸ emb.continuousAt.tendsto).eventually ha.2.2.2
  refine ⟨(reCLM.analyticAt _).comp ag,?_,?_⟩
  · change (A.P.system.unitChart A.P.unit x.bc x.p (embedPair (0,a))).re=_
    have hv : A.P.system.unitChart A.P.unit x.bc x.p (0,(a:ℂ)) =
        (C (A.P.unit (0,0))*A.P.system.contactFace x.bc x.p).eval (a:ℂ) := ha.2.2.1
    rw [h0,hv,←x.inputFace,eval_map]
    change (eval₂ ofRealHom (ofRealHom a) x.g).re = _
    rw [eval₂_at_apply]; rfl
  · filter_upwards [near] with z hz
    intro _
    change (A.input _).re=_
    rw [map_real_center]
    simpa only [G,System.realProfile,embedPair,GermPair.Node.bc,←Complex.ofReal_pow,Complex.re_ofReal_mul] using congrArg Complex.re hz

/-- At every zero of the actual projection on an admissible positive slice,
the physical companion is a positive radial power times Z. Its leading
polynomial is (K/e)g with K the true sheet weight. -/
theorem GermPair.Node.companion_one_profile (A : GermPair) (x : A.Node) (c : ℝ) (hc : A.cs=[c]) :
    let K := A.P.system.chartWeight x.bc x.p
    0<K ∧ ∃ Z : ℝ × ℝ → ℝ, ∀ a : ℝ, AnalyticAt ℝ Z (0,a) ∧ Z (0,a)=((K:ℝ)/A.P.e)*x.g.eval a ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 (0,a), 0<z.1 →
        let w := polyChart (realCenter x.b x.p) A.P.e x.p z
        realInput A.output w = 0 → fderiv ℝ (realInput A.input) w 1 = z.1^(K-A.P.e)*Z z := by
  intro K
  let e := A.P.e
  let p := x.p
  let speed := centerSlope x.b p e
  let B := realCenter x.b p
  let G := A.P.system.realProfile A.P.unit x.b p
  have he : 0<e := A.P.positive
  have hp : e < p := x.beyond
  have hk : p≤K := by
    have mass : 1 ≤ (A.P.system.contactPacket x.bc x.p).card := by
      have hm := x.mass
      rw [hc,List.length_singleton] at hm
      exact hm.le
    simpa only [one_mul] using A.P.system.packet_weight_le x.bc x.p 1 mass
  have hspeed0 : speed 0=0 := centerSlope_zero p e x.tangent
  have hspeed := centerSlope_analytic x.b p e
  have inAn : AnalyticAt ℝ (realInput A.input) 0 := by
    have h : AnalyticAt ℝ (fun z : ℂ => ((z.re:ℂ),(z.im:ℂ))) 0 :=
      ((ofRealCLM.analyticAt _).comp (reCLM.analyticAt _)).prod ((ofRealCLM.analyticAt _).comp (imCLM.analyticAt _))
    exact (reCLM.analyticAt _).comp ((A.analyticInput.restrictScalars (𝕜:=ℝ)).comp_of_eq h (by simp))
  refine ⟨(he.trans hp).trans_le hk,singleCompanion e p K c speed G,fun a => ?_⟩
  obtain ⟨hG,hG0,carry⟩ := GermPair.Node.input_profile A x a
  have hden : AnalyticAt ℝ (singleDen e p c speed) (0,a) :=
    analyticAt_const.add (analyticAt_const.mul ((analyticAt_const.mul (hspeed.comp_of_eq analyticAt_fst rfl)).add
      ((analyticAt_const.mul (analyticAt_fst.pow _)).mul analyticAt_snd)))
  have hden0 : singleDen e p c speed (0,a) = e := by simp [singleDen,hspeed0,zero_pow (by omega : p-e≠0)]
  have heR : (e:ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have hrad : AnalyticAt ℝ (radial G) (0,a) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1,0):ℝ × ℝ)).analyticAt _).comp hG.fderiv
  refine ⟨((analyticAt_const.mul hG).add (analyticAt_fst.mul hrad)).div hden (hden0.trans_ne heR),?_,?_⟩
  · change ((K:ℝ)*G (0,a)+0*radial G (0,a))/singleDen e p c speed (0,a)=_
    rw [hden0]; change G (0,a)=_ at hG0; rw [hG0]; ring
  · have ct : Continuous (polyChart B e p) := by unfold polyChart B realCenter; fun_prop
    have at0 : polyChart B e p (0,a)=0 := by
      have hb : B 0=0 := by
        obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero (he.trans hp).ne'
        simp [B,realCenter,eq,Finset.sum_range_succ',pow_succ,x.tangent 0 (Nat.zero_le _)]
      simp [polyChart,hb,zero_pow he.ne',zero_pow (he.trans hp).ne']
    have hct : Tendsto (polyChart B e p) (𝓝 (0,a)) (𝓝 0) := at0 ▸ ct.continuousAt.tendsto
    have hgerm := eventually_eventually_nhds.mpr carry
    filter_upwards [hct.eventually inAn.eventually_analyticAt,hct.eventually A.projection,hgerm,
      hG.eventually_analyticAt,hden.continuousAt.eventually_ne (hden0.trans_ne heR)] with z hf hproj hcarry hga hn hz
    dsimp only
    intro hzero
    obtain ⟨t,v⟩ := z
    have hpos : ∀ᶠ y : ℝ × ℝ in 𝓝 (t,v), 0<y.1 := continuous_fst.continuousAt.tendsto.eventually (lt_mem_nhds hz)
    apply single_companion_at he hp (hp.le.trans hk) hz hf.differentiableAt hga.differentiableAt
      (realCenter_deriv p e he x.tangent t) ((hcarry.and hpos).mono (fun _ hy => hy.1 hy.2)) _ hn
    simpa [hc,directions] using hproj.trans hzero

end MixedLoewner.PuiseuxSheets
