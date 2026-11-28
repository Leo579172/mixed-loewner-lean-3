import MixedLoewner.RawShear
import MixedLoewner.KernelAtNewCenter

/-! # The unnormalized analytic chart of a characteristic fit

An analytic input minus a finite characteristic wave sum always has a joint
chart before extracting any weight. The subtraction preserves its projection
in a full positive-side neighborhood of the ramification divisor. -/

noncomputable section
open Complex Filter Set
open scoped Topology BigOperators
namespace MixedLoewner.Characteristic

theorem directions_sub_analytic {F G : ℂ → ℝ} {z : ℂ}
    (hf : AnalyticAt ℝ F z) (hg : AnalyticAt ℝ G z) (vs : List ℂ) :
    directions vs (F-G) z = directions vs F z-directions vs G z := by
  induction vs generalizing z with
  | nil => rfl
  | cons v vs ih =>
    have hh : directions vs (F-G) =ᶠ[𝓝 z] directions vs F - directions vs G :=
      (hf.eventually_analyticAt.and hg.eventually_analyticAt).mono (fun w hw => ih hw.1 hw.2)
    change fderiv ℝ (directions vs (F-G)) z v = _
    rw [hh.fderiv_eq]
    change fderiv ℝ (fun y => directions vs F y-directions vs G y) z v = _
    rw [fderiv_sub (directions_analyticAt hf vs).differentiableAt
      (directions_analyticAt hg vs).differentiableAt]
    rfl

open RamifiedTrace

def centerHeight (B : ℝ → ℝ) (e : ℕ) (t : ℝ) := t^(e+1)*B t

theorem polyChart_center_analytic {B : ℝ → ℝ} (hb : AnalyticAt ℝ B 0) (e s : ℕ) (a : ℝ) :
    AnalyticAt ℝ (polyChart (centerHeight B e) e s) (0,a) := by
  have hB : AnalyticAt ℝ (fun z : ℝ × ℝ => B z.1) (0,a) := hb.comp_of_eq analyticAt_fst rfl
  exact ((analyticAt_fst.pow e).smul (analyticAt_const (v := (1:ℂ)))).add
    (((((analyticAt_fst.pow (e+1)).mul hB).add ((analyticAt_fst.pow s).mul analyticAt_snd))).smul
      (analyticAt_const (v := I)))

theorem kernel_fit_chart {d e s k : ℕ} (he : 0 < e) (hes : e < s) (c : Fin d → ℝ)
    {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0) {U : ℂ → ℝ} (hU : AnalyticAt ℝ U 0)
    (φ V : Fin d → ℝ → ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x = (x^(e:ℝ)⁻¹)^k*V i (x^(e:ℝ)⁻¹)) (a : ℝ) :
    ∃ A : ℝ × ℝ → ℝ, AnalyticAt ℝ A (0,a) ∧
      Carries (centerHeight B e) e s 0 a (U-kernel c φ) A ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 (0,a), 0<z.1 →
        let x := polyChart (centerHeight B e) e s z
        AnalyticAt ℝ U x ∧ AnalyticAt ℝ (kernel c φ) x ∧
        characteristicH c (U-kernel c φ) x=characteristicH c U x := by
  let C := polyChart (centerHeight B e) e s
  have hC : AnalyticAt ℝ C (0,a) := polyChart_center_analytic hB e s a
  have hC0 : C (0,a)=0 := by simp [C,polyChart,centerHeight,zero_pow he.ne',zero_pow (by omega : s≠0)]
  let W (i : Fin d) := waveChartProfile B (V i) (c i) e s k
  have wave (i : Fin d) := waveChartProfile_analytic hB (hV i) (c i) a he hes k
  let A (z : ℝ × ℝ) := U (C z) - ∑ i, Interpolation.barycentric c i*(z.1^k*W i z)
  have hA : AnalyticAt ℝ A (0,a) :=
    (hU.comp_of_eq hC hC0).sub (Finset.analyticAt_sum _ (fun i _ =>
      analyticAt_const.mul ((analyticAt_fst.pow k).mul (wave i).1)))
  have coord_eq (i : Fin d) (z : ℝ × ℝ) :
      coord (c i) (C z)=z.1^e+c i*(z.1^(e+1)*B z.1+z.1^s*z.2) := by
    simp only [coord_apply,C,polyChart,centerHeight,add_re,add_im,smul_re,smul_im,one_re,one_im,I_re,I_im,smul_eq_mul,mul_zero,mul_one,add_zero,zero_add]
  have hfit : Carries (centerHeight B e) e s 0 a (U-kernel c φ) A := by
    filter_upwards [eventually_all.mpr (fun i => (wave i).2.2)] with z hh hz
    simp only [pow_zero,one_mul]
    change U (C z)-(∑ i, Interpolation.barycentric c i*φ i (coord (c i) (C z)))=_
    dsimp only [A]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [shape i,coord_eq,hh i hz]
  refine ⟨A,hA,hfit,?_⟩
  have hcU : ∀ᶠ z in 𝓝 ((0,a):ℝ × ℝ), AnalyticAt ℝ U (C z) :=
    (hC0 ▸ hC.continuousAt.tendsto).eventually hU.eventually_analyticAt
  have hφ (i : Fin d) : ∀ᶠ z in 𝓝 ((0,a):ℝ × ℝ), 0<z.1 → AnalyticAt ℝ (φ i) (coord (c i) (C z)) := by
    have ho := ordinary_profile_analytic (hV i) e he k (shape i)
    have hc : Tendsto (fun z => coord (c i) (C z)) (𝓝 (0,a)) (𝓝 0) := by
      simpa only [hC0,map_zero] using (coord (c i)).continuous.continuousAt.tendsto.comp hC.continuousAt.tendsto
    have hu : AnalyticAt ℝ (waveChartUnit B (c i) e s) (0,a) := by
      have hB' : AnalyticAt ℝ (fun z : ℝ × ℝ => B z.1) (0,a) := hB.comp_of_eq analyticAt_fst rfl
      exact (analyticAt_const.add ((analyticAt_const.mul analyticAt_fst).mul hB')).add
        ((analyticAt_const.mul (analyticAt_fst.pow _)).mul analyticAt_snd)
    have h₀ : 0 < waveChartUnit B (c i) e s (0,a) := by
      simp [waveChartUnit,zero_pow (by omega : s-e ≠ 0)]
    filter_upwards [hc.eventually (eventually_nhdsWithin_iff.mp ho),hu.continuousAt.eventually (lt_mem_nhds h₀)] with z hφ hu hz
    apply hφ
    change 0 < coord (c i) (C z)
    have hpow : z.1^s = z.1^e*z.1^(s-e) := by rw [← pow_add]; congr 1; omega
    have eqn : coord (c i) (C z)=z.1^e*waveChartUnit B (c i) e s z := by
      rw [coord_eq,hpow]; simp only [waveChartUnit,pow_succ]; ring
    rw [eqn]; exact mul_pos (pow_pos hz _) hu
  filter_upwards [hcU,eventually_all.mpr hφ] with z hu hφ hz
  have hw : AnalyticAt ℝ (kernel c φ) (C z) := by
    unfold kernel waves
    apply Finset.analyticAt_sum
    intro i _
    exact analyticAt_const.mul ((hφ i hz).comp ((coord (c i)).analyticAt _))
  refine ⟨hu,hw,?_⟩
  change directions _ (U-kernel c φ) (C z)=_
  rw [directions_sub_analytic hu hw]
  change characteristicH c U (C z)-characteristicH c (kernel c φ) (C z)=_
  rw [characteristicH_kernel c φ _ (fun i => hφ i hz),sub_zero]


/-- The derivative of the moving center with respect to the physical
abscissa x=t^e. -/
def physicalCenterSlope (B : ℝ → ℝ) (e : ℕ) (t : ℝ) :=
  centerSpeed e 1 B t - 1

theorem centerHeight_deriv {B : ℝ → ℝ} {e : ℕ} (he : 0 < e) {t : ℝ} (hB : DifferentiableAt ℝ B t) :
    HasDerivAt (centerHeight B e) ((e:ℝ)*t^(e-1)*physicalCenterSlope B e t) t := by
  have h := (characteristicAbscissa_derivative hB e he 1).sub (hasDerivAt_pow e t)
  convert h using 1
  · funext x
    simp [centerHeight,characteristicAbscissa]
  · simp only [physicalCenterSlope]; ring

/-- M1 followed by F1 for a physical analytic input. The input rows are
ordinary vertical traces with their specified admissible Puiseux scaling.
The kernel, the fit, the primitive, and the first shear are all outputs. -/
theorem first_shear_of_input_rows {d e s h k : ℕ} (hd : 0 < d) (he : 0 < e) (hes : e < s)
    (c w : Fin d → ℝ) (hc : Function.Injective c) (hweights : ∀ i, 0 < w i) (hsum : ∑ i, w i=1)
    (hk : e*(2*d-1) ≤ k)
    {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0) {U : ℂ → ℝ} (hU : AnalyticAt ℝ U 0)
    (rows : Fin d → ℝ → ℝ) (hr : ∀ j, AnalyticAt ℝ (rows j) 0)
    (hrows : ∀ j : Fin d, ∀ᶠ t in 𝓝[>] (0:ℝ),
      verticalDerivs j.val U (centerPoint e B t) = t^(k-e*j.val)*rows j t)
    {P : ℝ × ℝ → ℝ} (hP : AnalyticAt ℝ P (0,0))
    (hprojected : Carries (centerHeight B e) e s h 0 (characteristicH c U) P)
    (hPn : ¬ (∀ᶠ a in 𝓝 0, P (0,a)=0)) :
    ∃ (φ V : Fin d → ℝ → ℝ) (S : ℝ × ℝ → ℝ) (J : ℝ → ℝ),
      let F := U - kernel c φ
      let C := polyChart (centerHeight B e) e s
      let b' := physicalCenterSlope B e
      (∀ i, AnalyticAt ℝ (V i) 0 ∧ ∀ x, φ i x=(x^(e:ℝ)⁻¹)^k*V i (x^(e:ℝ)⁻¹)) ∧
      (∀ j<d, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j F (centerPoint e B t)=0) ∧
      AnalyticAt ℝ S (0,0) ∧ AnalyticAt ℝ J 0 ∧ J 0=0 ∧
      deriv J =ᶠ[𝓝 0] (fun a => P (0,a)) ∧
      (∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), 0<z.1 →
        characteristicY c w F (C z) + b' z.1*characteristicH c F (C z)*(∑ i, w i/(1+c i*b' z.1)) =
        z.1^(h+(s-e))*S z) ∧
      (∀ᶠ a in 𝓝 0, S (0,a) = (((h+s:ℕ):ℝ)*J a - (s:ℝ)*a*P (0,a))/(e:ℝ)) := by
  obtain ⟨φ,V,hV,hkernel⟩ := physical_mixed_kernel (r:=0) hd he c w hc hweights k hk hB rows hr
  obtain ⟨A,hA,hraw,hfit⟩ := kernel_fit_chart he hes c hB hU φ V (fun i => (hV i).1)
    (fun i => (hV i).2) 0
  let C := polyChart (centerHeight B e) e s
  have center (t : ℝ) : C (t,0)=centerPoint e B t := by
    apply Complex.ext
    · simp only [C,polyChart,centerPoint,add_re,smul_re,one_re,I_re,smul_eq_mul,mul_one,mul_zero,add_zero]
    · simp only [C,polyChart,centerPoint,add_im,smul_im,one_im,I_im,smul_eq_mul,mul_zero,zero_add,
        add_zero,mul_one,centerHeight]
  have line : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝[>] 0) (𝓝 (0,0)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have zeroRows (j : ℕ) (hj : j<d) : ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (U-kernel c φ) (C (t,0))=0 := by
    let i : Fin d := ⟨j,hj⟩
    filter_upwards [hkernel,line.eventually hfit,self_mem_nhdsWithin,hrows i] with t hk' hf ht hu
    have H := (hk'.2 i)
    have heq : verticalDerivs j (kernel c φ) (C (t,0))=verticalDerivs j U (C (t,0)) := by
      rw [center]
      simpa [physicalRow,mixedOrder,i,hj] using H.trans (by simpa [i,mixedOrder,hj] using hu.symm)
    change directions (List.replicate j I) (U-kernel c φ) _=0
    rw [directions_sub_analytic (hf ht).1 (hf ht).2.1]
    exact sub_eq_zero.mpr heq.symm
  have hpc : Carries (centerHeight B e) e s h 0 (characteristicH c (U-kernel c φ)) P := by
    filter_upwards [hfit,hprojected] with z hz hp ht
    exact (hz ht).2.2.trans (hp ht)
  have hslope : AnalyticAt ℝ (physicalCenterSlope B e) 0 :=
    (centerSpeed_analytic hB e 1).sub analyticAt_const
  have hs0 : physicalCenterSlope B e 0=0 := by simp [physicalCenterSlope,centerSpeed]
  have hder := hB.eventually_analyticAt.mono (fun t ht => centerHeight_deriv he ht.differentiableAt)
  obtain ⟨S,J,hs⟩ := raw_first_shear hd he hes c w hsum hslope hs0 hder hA hP
    (hfit.mono (fun z hh hz => (hh hz).1.sub (hh hz).2.1)) hraw hpc hPn zeroRows
  refine ⟨φ,V,S,J,hV,?_,hs⟩
  intro j hj; simpa only [center] using zeroRows j hj

end MixedLoewner.Characteristic
