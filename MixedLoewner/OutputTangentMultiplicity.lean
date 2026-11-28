import MixedLoewner.PolarContact
import MixedLoewner.NormalizedMixedOperator

/-! True multiplicity and transverse coefficient of the effective output
angular polynomial at a real tangent of multiplicity at least d. -/
noncomputable section
open Complex Filter Set Polynomial
open scoped Topology
namespace MixedLoewner.SlopeOperator
open Analytic Crossings

private theorem contact_unique {f : ℝ→ℂ} {x : ℝ} {n m : ℕ} {a b : ℂ}
    (h : AngularContact f x n a) (j : AngularContact f x m b) : n=m ∧ a=b := by
  obtain ⟨na,U,hu,eu,ef⟩ := h
  obtain ⟨nb,V,hv,ev,eg⟩ := j
  have hs (W : ℝ→ℂ) (k : ℕ) (e : ∀ᶠ y in 𝓝 x, f y=((y-x:ℝ):ℂ)^k*W y) :
      f =ᶠ[𝓝 x] fun y=>(y-x)^k • W y := by simpa only [Complex.real_smul,Complex.ofReal_pow] using e
  have eq : n=m := AnalyticAt.unique_eventuallyEq_pow_smul_nonzero (𝕜:=ℝ) (z₀:=x) (f:=f)
      ⟨U,hu,eu ▸ na,hs _ _ ef⟩ ⟨V,hv,ev ▸ nb,hs _ _ eg⟩
  refine ⟨eq,?_⟩
  subst m
  rw [←eu,←ev]
  apply tendsto_nhds_unique_of_eventuallyEq
    (hu.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi x)))
    (hv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [ef.filter_mono (nhdsWithin_le_nhds (s:=Ioi x)),eg.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with y hy hz (hp : x<y)
  exact mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (sub_pos.mpr hp).ne')) (hy.symm.trans hz)

private theorem contact_arctan {f : ℝ→ℂ} {t : ℝ} {n : ℕ} {a : ℂ} (h : AngularContact f t n a) :
    AngularContact (fun x=>f (t+Real.arctan x)) 0 n a := by
  obtain ⟨na,U,hu,u0,fac⟩ := h
  have hAt : AnalyticAt ℝ Real.arctan 0 := Real.contDiff_arctan.contDiffAt.analyticAt
  obtain ⟨P,hP⟩ := hAt
  have hd := hP.has_fpower_series_dslope_fslope.analyticAt
  let d := fun x=>((dslope Real.arctan 0 x:ℝ):ℂ)
  let g := fun x=>t+Real.arctan x
  have hg : AnalyticAt ℝ g 0 := analyticAt_const.add hP.analyticAt
  have g0 : g 0=t := by simp [g]
  have hds : d 0=1 := by simp [d,dslope_same,Real.deriv_arctan]
  refine ⟨na,fun x=>d x^n*U (g x),(((ofRealCLM.analyticAt _).comp hd).pow n).mul (hu.comp_of_eq hg g0),by simp [hds,g0,u0],?_⟩
  filter_upwards [(g0 ▸ hg.continuousAt.tendsto).eventually fac] with x hx
  change f (g x)=_ at hx
  have eq : (x:ℂ)*d x=(Real.arctan x:ℝ) := by
    dsimp only [d]
    exact_mod_cast (show x * dslope Real.arctan 0 x=Real.arctan x by simpa [smul_eq_mul] using sub_smul_dslope Real.arctan 0 x)
  rw [hx]
  simp only [g,add_sub_cancel_left,sub_zero]
  rw [←eq,mul_pow,mul_assoc]

private theorem principal_prefactor (u : ℂ) (hu : ‖u‖=1) (bs : List ℂ) :
    angularPrincipal bs u = ((rotateFactors u bs).map Characteristic.prefactor).prod / u^bs.length := by
  have he (xs : List ℂ) : angularPrincipal xs 1=(xs.map Characteristic.prefactor).prod := by
    induction xs with
    | nil => simp [angularPrincipal]
    | cons b xs ih =>
      change (-ax b*ycoord 1+ay b*xcoord 1)*angularPrincipal xs 1=Characteristic.prefactor b*_
      rw [ih]
      congr 1
      simp [xcoord,ycoord,ay,Characteristic.prefactor]; ring
  have rot := angularPrincipal_rotation u hu bs 1
  rw [mul_one,he] at rot
  apply (eq_div_iff (pow_ne_zero _ (show u≠0 by intro hz; simp [hz] at hu))).mpr
  simpa [mul_comm] using rot.symm

private theorem poly_contact {p : FormalMultilinearSeries ℝ ℂ ℂ} {e : ℕ}
    (hq : initialAngular p e ≠ 0) (t : ℝ) :
    let u := angle t
    let Q := initialAngular p e
    AngularContact (fun x : ℝ=>effectiveAngleExtension p e ((t+Real.arctan x:ℝ):ℂ)) 0
      (Q.roots.count u) (angularLeading Q e (slopeDirection u)) := by
  let Q := initialAngular p e
  let u := angle t
  let h := slopeDirection u
  have hn : h 0≠0 := by rw [show h 0=u from slopeDirection_zero u]; exact norm_ne_zero_iff.mp (by rw [angle_norm]; norm_num)
  obtain ⟨V,hv,vn,fac⟩ := angular_chart_factor Q hq e (slopeDirection_analytic u) (slopeDirection_deriv_ne (angle_norm t)) hn
  have ec := angularLeading_eq_of_factor hv.continuousAt fac
  have h0 : h 0=u := slopeDirection_zero u
  have ha (s : ℝ) : anglePoint (s:ℂ)=angle s := by rw [angle_eq_circle]; simp [anglePoint,circleMap_zero]
  have he (x : ℝ) : h (x:ℂ)=anglePoint ((t+Real.arctan x:ℝ):ℂ) := by
    simp only [h,slopeDirection,←Complex.ofReal_arctan,ha,angle_add,u]
  dsimp only
  refine ⟨ec ▸ vn,fun y : ℝ=>V (y:ℂ), (hv.restrictScalars (𝕜:=ℝ)).comp_of_eq (ofRealCLM.analyticAt _) (by simp),by simpa using ec.symm,?_⟩
  filter_upwards with y
  have fp := fac (y:ℂ)
  change Q.eval (h (y:ℂ)) / h (y:ℂ)^e = (y:ℂ)^(Q.roots.count (h 0))*V (y:ℂ) at fp
  rw [h0,he] at fp
  simpa only [effectiveAngleExtension,Q,inv_pow,div_eq_inv_mul,sub_zero] using fp

/-- The effective output has boundary multiplicity m−d, and the phase of
its chart coefficient is the rotated physical characteristic prefactor
times a real nonzero scalar. The result includes m=d. -/
theorem output_tangent_contact {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (bs : List ℂ) (hb : ∀ b∈bs, ‖b‖<1) (e : ℕ) (he : EffectiveDegree p bs (e+bs.length)) (t : ℝ)
    (hm : bs.length ≤ (inputSlope (p (e+bs.length)) (angle t)).rootMultiplicity 0) :
    let P := p (e+bs.length)
    let m := (inputSlope P (angle t)).rootMultiplicity 0
    let Q := initialAngular (outputTaylor p bs) e
    let u := angle t
    Q.roots.count u=m-bs.length ∧ ∃ τ : ℝ, τ≠0 ∧
      angularLeading Q e (slopeDirection u) = (τ:ℂ)*((rotateFactors u bs).map Characteristic.prefactor).prod / u^bs.length := by
  let P := p (e+bs.length)
  let f := angularInput P
  let Q := initialAngular (outputTaylor p bs) e
  let u := angle t
  let m := (inputSlope P u).rootMultiplicity 0
  have fn := effective_input_angle_ne_zero he
  have ff (x : ℝ) : AnalyticAt ℝ f x := P.analyticAt.comp (analyticAt_pi_iff.mpr fun _=>angle_analytic x)
  have ha : AnalyticOnNhd ℝ f univ := fun x _=>ff x
  have nf : (ff t).order≠⊤ := by
    intro z
    have hz := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ t) ((ff t).order_eq_top_iff.mp z)
    exact fn (funext fun x=>hz (mem_univ x))
  obtain ⟨J⟩ := exists_scalar_jet (ff t) nf
  have jm : J.order=m := (congrArg Prod.fst J.data).symm.trans (angularInput_order_eq_rootMultiplicity P fn t)
  have hj : AngularContact (fun x=>(f x:ℂ)) t m (J.unit t:ℝ) := by
    refine ⟨Complex.ofReal_ne_zero.mpr J.nonzero,fun x=>((J.unit x:ℝ):ℂ),(ofRealCLM.analyticAt _).comp J.regular,rfl,?_⟩
    filter_upwards [J.expansion] with x hx
    simpa only [Complex.ofReal_mul,Complex.ofReal_pow,jm] using congrArg Complex.ofReal hx
  have hpol := polar_exact_contact bs hb e m hm hj
  have er : (fun x : ℝ=>effectiveAngleExtension (outputTaylor p bs) e (x:ℂ))=polarApply bs e (fun x=>(f x:ℂ)) := by
    funext x
    exact (effectiveAngleExtension_mixed p bs e x).trans (diagonalAgreement bs e P x)
  rw [←er] at hpol
  have hQ : Q≠0 := by
    obtain ⟨_,_,w,hw⟩ := effectiveDegree_output_order he
    have first : ∃ z : ℂ, outputTaylor p bs e (fun _=>z)≠0 := by
      let Pred (j : ℕ) := ∃ z : ℂ, outputTaylor p bs j (fun _=>z)≠0
      exact (congrArg Pred (show e+bs.length-bs.length=e by omega)).mp ⟨w,hw⟩
    exact initialAngular_ne_zero first
  have result := contact_unique (poly_contact hQ t) (contact_arctan hpol)
  refine ⟨result.1, (m.descFactorial bs.length:ℝ)*J.unit t,?_,?_⟩
  · exact mul_ne_zero (by exact_mod_cast (Nat.descFactorial_eq_zero_iff_lt.not.mpr (not_lt.mpr hm))) J.nonzero
  · rw [result.2,principal_prefactor u (angle_norm t)]
    push_cast
    ring

/-- Once the input multiplicity reaches d, the output enters the unit
boundary root set exactly when the input multiplicity strictly exceeds d. -/
theorem output_boundary_iff {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (bs : List ℂ) (hb : ∀ b∈bs, ‖b‖<1) (e : ℕ) (he : EffectiveDegree p bs (e+bs.length)) (t : ℝ)
    (hm : bs.length ≤ (inputSlope (p (e+bs.length)) (angle t)).rootMultiplicity 0) :
    angle t ∈ boundaryRoots (initialAngular (outputTaylor p bs) e) ↔
      bs.length < (inputSlope (p (e+bs.length)) (angle t)).rootMultiplicity 0 := by
  have h := (output_tangent_contact bs hb e he t hm).1
  simp only [boundaryRoots,Finset.mem_filter,Multiset.mem_toFinset,angle_norm,and_true,← Multiset.count_pos]
  rw [h]
  omega

end MixedLoewner.SlopeOperator
