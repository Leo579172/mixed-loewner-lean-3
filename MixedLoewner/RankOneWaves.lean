import MixedLoewner.RankOneInduction
import MixedLoewner.KernelFitChart

/-! # First decisions from the actual matched characteristic waves -/
noncomputable section
open Complex Polynomial Filter Set Finset
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Characteristic Crossings PolynomialSites

def baseHeight (D : MeasuredChart) (t : ℝ) : ℝ :=
  ∑ j∈range D.p, t^(j-(D.P.e+1))*D.b j

theorem baseHeight_analytic (D : MeasuredChart) : AnalyticAt ℝ D.baseHeight 0 :=
  Finset.analyticAt_sum _ (fun _ _ => (analyticAt_id.pow _).mul analyticAt_const)

theorem centerHeight_baseHeight (D : MeasuredChart) (tan : ∀ j≤D.P.e, D.b j=0) :
    centerHeight D.baseHeight D.P.e=D.B := by
  funext t
  simp only [centerHeight,baseHeight,B,realCenter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j≤D.P.e
  · simp [tan j h]
  · rw [←mul_assoc,←pow_add,show D.P.e+1+(j-(D.P.e+1))=j by omega]

private theorem y_sub {d : ℕ} (c w : Fin d→ℝ) {U K : ℂ→ℝ} {z : ℂ}
    (hu : AnalyticAt ℝ U z) (hk : AnalyticAt ℝ K z) :
    characteristicY c w (U-K) z=characteristicY c w U z-characteristicY c w K z := by
  unfold characteristicY
  simp only [directions_sub_analytic hu hk,mul_sub,Finset.sum_sub_distrib]

private theorem y_analytic {d : ℕ} (c w : Fin d→ℝ) {U : ℂ→ℝ} {z : ℂ}
    (hu : AnalyticAt ℝ U z) : AnalyticAt ℝ (characteristicY c w U) z :=
  Finset.analyticAt_sum _ (fun _ _ => analyticAt_const.mul (directions_analyticAt hu _))

/-- The fitted residual contributes the positive primitive of the true
projected face. Only the ordinary wave shapes, their matched vertical jets,
and a normalized profile for the kernel companion are supplied. -/
theorem fitted_primitive_normalized (D : MeasuredChart) {d : ℕ} (hd : 0<d) (hp : D.P.e<D.p)
    (tan : ∀ j≤D.P.e, D.b j=0) (c w : Fin d→ℝ) (hw : ∑ i,w i=1)
    (U : ℂ→ℝ) (hU : AnalyticAt ℝ U 0) (proj : characteristicH c U =ᶠ[𝓝 0] realInput D.F)
    (φ V : Fin d→ℝ→ℝ) (k : ℕ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(D.P.e:ℝ)⁻¹)^k*V i (x^(D.P.e:ℝ)⁻¹))
    (jets : ∀ j<d, ∀ᶠ t : ℝ in 𝓝[>] 0, verticalDerivs j (U-kernel c φ) (D.chart (t,0))=0)
    (m : ℕ) (A : ℝ×ℝ→ℝ) (hA : ∀ v : ℝ, AnalyticAt ℝ A (0,v) ∧
      Carries D.B D.P.e D.p m v (characteristicY c w (kernel c φ)) A) :
    ∃ S : ℝ×ℝ→ℝ,
      D.Fits (fun z => characteristicY c w U z-characteristicY c w (kernel c φ) z) S (D.K+(D.p-D.P.e)) ∧
      ∀ v : ℝ, AnalyticAt ℝ S (0,v) ∧ S (0,v)=((D.K+D.p:ℕ):ℝ)/D.P.e*(zeroPrimitive D.face).eval v := by
  let F := U-kernel c φ
  let speed := centerSlope D.b D.p D.P.e
  let Y := characteristicY c w U
  let YK := characteristicY c w (kernel c φ)
  let den (z : ℝ×ℝ) := ∑ i,w i/(1+c i*speed z.1)
  let hv (z : ℝ×ℝ) := z.1^D.K*D.H z
  let n := D.K+(D.p-D.P.e)
  let W (z : ℝ×ℝ) := Y (D.chart z)-z.1^m*A z + speed z.1*hv z*den z +
    z.1^n*((D.p:ℝ)/D.P.e*z.2*D.H z)
  have he := D.P.positive
  have sp : AnalyticAt ℝ speed 0 := centerSlope_analytic D.b D.p D.P.e
  have sp0 : speed 0=0 := centerSlope_zero _ _ tan
  have center := D.centerHeight_baseHeight tan
  have lift (v : ℝ) := kernel_fit_chart he hp c D.baseHeight_analytic hU φ V hV shape v
  simp only [center] at lift
  have reg (v : ℝ) : ∀ᶠ z : ℝ×ℝ in 𝓝 (0,v), 0<z.1 →
      AnalyticAt ℝ U (D.chart z) ∧ AnalyticAt ℝ (kernel c φ) (D.chart z) ∧
      characteristicH c F (D.chart z)=realInput D.F (D.chart z) := by
    obtain ⟨_,_,_,hh⟩ := lift v
    filter_upwards [hh,(D.chart_tends v).eventually proj] with z h hp hz
    exact ⟨(h hz).1,(h hz).2.1,(h hz).2.2.trans hp⟩
  have cap : Carries D.B D.P.e D.p D.K 0 (characteristicH c F) D.H := by
    filter_upwards [reg 0,(D.profile 0).2.2] with z hr h0 hz
    exact (hr hz).2.2.trans (h0 hz)
  have centerDer : ∀ᶠ t in 𝓝 0, HasDerivAt D.B ((D.P.e:ℝ)*t^(D.P.e-1)*speed t) t :=
    Eventually.of_forall (realCenter_deriv _ _ he tan)
  have aw (v : ℝ) : AnalyticAt ℝ W (0,v) := by
    have chartAn : AnalyticAt ℝ D.chart (0,v) := by
      unfold chart
      rw [←center]
      exact polyChart_center_analytic D.baseHeight_analytic _ _ _
    have chart0 : D.chart (0,v)=0 := tendsto_nhds_unique chartAn.continuousAt.tendsto (D.chart_tends v)
    have ya : AnalyticAt ℝ (fun z => Y (D.chart z)) (0,v) := (y_analytic c w hU).comp_of_eq chartAn chart0
    have hs : AnalyticAt ℝ (fun z : ℝ×ℝ => speed z.1) (0,v) := sp.comp_of_eq analyticAt_fst rfl
    have ds : AnalyticAt ℝ den (0,v) := Finset.analyticAt_sum _ fun i _ =>
      analyticAt_const.div (analyticAt_const.add (analyticAt_const.mul hs)) (by simp [sp0])
    have P := (D.profile v).1
    exact (((ya.sub ((analyticAt_fst.pow m).mul (hA v).1)).add
      ((hs.mul ((analyticAt_fst.pow _).mul P)).mul ds))).add
      ((analyticAt_fst.pow _).mul ((analyticAt_const.mul analyticAt_snd).mul P))
  have agree (v : ℝ) : ∀ᶠ z : ℝ×ℝ in 𝓝 (0,v),0<z.1 →
      W z=rawCorrected c w D.B speed D.P.e D.p D.K F D.H z := by
    filter_upwards [reg v,(hA v).2,(D.profile v).2.2] with z hr hker hproj ht
    have ysub := y_sub c w (hr ht).1 (hr ht).2.1
    change characteristicY c w F (D.chart z)=Y (D.chart z)-YK (D.chart z) at ysub
    have hker' : YK (D.chart z)=z.1^m*A z := hker ht
    have hproj' : realInput D.F (D.chart z)=hv z := hproj ht
    change _ =characteristicY c w F (D.chart z)+speed z.1*characteristicH c F (D.chart z)*den z+_
    rw [ysub,(hr ht).2.2,hproj',hker']
  obtain ⟨L,hL,hraw,_⟩ := lift 0
  obtain ⟨S,hS⟩ := raw_first_shear_extension hd he hp c w hw sp sp0 centerDer hL (D.profile 0).1
    ((reg 0).mono (fun _ hh ht => (hh ht).1.sub (hh ht).2.1)) hraw cap D.face D.face_ne
    (Eventually.of_forall fun v => (D.profile v).2.1) jets W aw agree
  refine ⟨S,?_,fun v => ⟨(hS v).1,(hS v).2.1⟩⟩
  intro v
  filter_upwards [(hS v).2.2,(hA v).2,(D.profile v).2.2] with z hnorm hk hproj ht hzero
  have hz : D.H z=0 := (mul_eq_zero.mp ((hproj ht).symm.trans hzero)).resolve_left (pow_ne_zero _ ht.ne')
  change Y (D.chart z)-YK (D.chart z)=_
  rw [show YK (D.chart z)=z.1^m*A z from hk ht]
  simpa only [W,hv,hz,mul_zero,zero_mul,add_zero] using hnorm

theorem fitted_primitive (D : MeasuredChart) {d : ℕ} (hd : 0<d) (hp : D.P.e<D.p)
    (tan : ∀ j≤D.P.e, D.b j=0) (c w : Fin d→ℝ) (hw : ∑ i,w i=1)
    (U : ℂ→ℝ) (hU : AnalyticAt ℝ U 0) (proj : characteristicH c U =ᶠ[𝓝 0] realInput D.F)
    (φ V : Fin d→ℝ→ℝ) (k : ℕ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(D.P.e:ℝ)⁻¹)^k*V i (x^(D.P.e:ℝ)⁻¹))
    (jets : ∀ j<d, ∀ᶠ t : ℝ in 𝓝[>] 0, verticalDerivs j (U-kernel c φ) (D.chart (t,0))=0)
    (m : ℕ) (A : ℝ×ℝ→ℝ) (hA : ∀ v : ℝ, AnalyticAt ℝ A (0,v) ∧
      Carries D.B D.P.e D.p m v (characteristicY c w (kernel c φ)) A) :
    ∃ (S : ℝ×ℝ→ℝ) (a : ℝ), 0<a ∧
      D.Fits (fun z => characteristicY c w U z-characteristicY c w (kernel c φ) z) S (D.K+(D.p-D.P.e)) ∧
      ∀ v : ℝ, AnalyticAt ℝ S (0,v) ∧ S (0,v)=a*(zeroPrimitive D.face).eval v := by
  obtain ⟨S,fit,hS⟩ := D.fitted_primitive_normalized hd hp tan c w hw U hU proj φ V k hV shape jets m A hA
  have positive : 0<((D.K+D.p:ℕ):ℝ)/D.P.e :=
    div_pos (by exact_mod_cast (show 0<D.K+D.p by have := D.positive; omega)) (by exact_mod_cast D.P.positive)
  exact ⟨S,_,positive,fit,hS⟩

/-- A full kernel of degree at most one with the inherited linear sign now
decides the measured chart without any raw complementary profile input. -/
theorem rankOne_of_fitted_waves (D : MeasuredChart) {d : ℕ} (hd : 0<d) (hp : D.P.e<D.p)
    (tan : ∀ j≤D.P.e, D.b j=0) (c w : Fin d→ℝ) (hw : ∑ i,w i=1)
    (U : ℂ→ℝ) (hU : AnalyticAt ℝ U 0) (proj : characteristicH c U =ᶠ[𝓝 0] realInput D.F)
    (sign : Bool) (φ V : Fin d→ℝ→ℝ) (k : ℕ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(D.P.e:ℝ)⁻¹)^k*V i (x^(D.P.e:ℝ)⁻¹))
    (jets : ∀ j<d, ∀ᶠ t : ℝ in 𝓝[>] 0, verticalDerivs j (U-kernel c φ) (D.chart (t,0))=0)
    (m : ℕ) (Q : ℝ[X]) (A : ℝ×ℝ→ℝ) (hq : Q≠0) (deg : Q.natDegree≤1)
    (signQ : Q.natDegree=1 → posSign Q.leadingCoeff=sign)
    (hA : ∀ v : ℝ, AnalyticAt ℝ A (0,v) ∧ A (0,v)=Q.eval v ∧
      Carries D.B D.P.e D.p m v (characteristicY c w (kernel c φ)) A)
    (iso : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput D.F z=0 → characteristicY c w U z≠0) :
    D.RankOneDecision (characteristicY c w U) sign := by
  obtain ⟨S,a,ha,raw,hS⟩ := D.fitted_primitive hd hp tan c w hw U hU proj φ V k hV shape jets m A
    (fun v => ⟨(hA v).1,(hA v).2.2⟩)
  have ker : D.Fits (characteristicY c w (kernel c φ)) A m := fun v =>
    ((hA v).2.2).mono fun z h ht _ => h ht
  exact D.rankOneDecision_of_profiles _ _ _ raw ker hq ha hS (fun v => ⟨(hA v).1,(hA v).2.1⟩) deg signQ iso

end MixedLoewner.PuiseuxSheets.MeasuredChart
