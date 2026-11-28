import MixedLoewner.PaperFirstPrimitive

/-! # The raw input face at a measured chart

The mixed Cauchy fit has a single input face on all finite real slopes.
Its angular polynomial is the iterated primitive with all integration
constants fixed by the matched traces. -/
noncomputable section
open Complex Polynomial Filter Set Finset
open scoped Topology BigOperators
namespace MixedLoewner.Characteristic
open RamifiedTrace

/-- Successive integrations recover every input jet from the projected face. -/
theorem raw_boundary_primitive {d : ℕ} {g : ℝ→ℝ} {P : ℝ[X]}
    (hg : AnalyticAt ℝ g 0) (jets : ∀ j<d, iteratedDeriv j g 0=0)
    (top : iteratedDeriv d g =ᶠ[𝓝 0] P.eval) :
    g =ᶠ[𝓝 0] ((zeroPrimitive^[d]) P).eval := by
  induction d generalizing P with
  | zero => simpa using top
  | succ n ih =>
    have han : AnalyticAt ℝ (iteratedDeriv n g) 0 := by
      simpa only [iteratedDeriv_eq_iterate] using hg.iterated_deriv n
    have prev := zeroPrimitive_local han (jets n (by omega)) (by
      rwa [←iteratedDeriv_succ] : deriv (iteratedDeriv n g) =ᶠ[𝓝 0] P.eval)
    simpa only [Function.iterate_succ_apply] using ih (fun j hj=>jets j (by omega)) prev

/-- The same zero-trace characteristic residual has normalized fitted
weight and the explicit d-fold primitive at all real slopes. -/
theorem raw_fitted_input_polynomial {d e s k h : ℕ} (he : 0<e) (hes : e<s)
    (c : Fin d→ℝ) {B speed : ℝ→ℝ} (hb : AnalyticAt ℝ B 0)
    (hsp : AnalyticAt ℝ speed 0) (hsp0 : speed 0=0)
    (hB : ∀ᶠ t in 𝓝 0, HasDerivAt (centerHeight B e) ((e:ℝ)*t^(e-1)*speed t) t)
    (U : ℂ→ℝ) (hU : AnalyticAt ℝ U 0) (φ V : Fin d→ℝ→ℝ)
    (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(e:ℝ)⁻¹)^k*V i (x^(e:ℝ)⁻¹))
    {H : ℝ×ℝ→ℝ} (hH : AnalyticAt ℝ H (0,0)) (P : ℝ[X]) (hP : P≠0)
    (face : (fun u=>H (0,u)) =ᶠ[𝓝 0] P.eval)
    (proj : Carries (centerHeight B e) e s h 0 (characteristicH c U) H)
    (jets : ∀ j<d, ∀ᶠ t : ℝ in 𝓝[>] 0,
      verticalDerivs j (U-kernel c φ) (polyChart (centerHeight B e) e s (t,0))=0) :
    ∃ G : ℝ×ℝ→ℝ, ∀ a : ℝ, AnalyticAt ℝ G (0,a) ∧
      G (0,a)=((zeroPrimitive^[d]) P).eval a ∧
      Carries (centerHeight B e) e s (h+d*s) a (U-kernel c φ) G := by
  let C := polyChart (centerHeight B e) e s
  let W (z : ℝ×ℝ) := U (C z)-∑ i, Interpolation.barycentric c i*
    (z.1^k*waveChartProfile B (V i) (c i) e s k z)
  have chartAnalytic (a : ℝ) : AnalyticAt ℝ C (0,a) := polyChart_center_analytic hb _ _ _
  have chart0 (a : ℝ) : C (0,a)=0 := by
    simp [C,polyChart,centerHeight,zero_pow he.ne',zero_pow (by omega : s≠0)]
  have reg (a : ℝ) : AnalyticAt ℝ W (0,a) := (hU.comp_of_eq (chartAnalytic a) (chart0 a)).sub
    (Finset.analyticAt_sum _ fun i _=>analyticAt_const.mul ((analyticAt_fst.pow _).mul
      (waveChartProfile_analytic hb (hV i) (c i) a he hes k).1))
  have unscaled (a : ℝ) : Carries (centerHeight B e) e s 0 a (U-kernel c φ) W := by
    filter_upwards [eventually_all.mpr (fun i=>(waveChartProfile_analytic hb (hV i) (c i) a he hes k).2.2)] with z hz ht
    have coord_eq (i : Fin d) : coord (c i) (C z)=z.1^e+c i*(z.1^(e+1)*B z.1+z.1^s*z.2) := by
      simp only [coord_apply,C,polyChart,centerHeight,add_re,add_im,smul_re,smul_im,
        one_re,one_im,I_re,I_im,smul_eq_mul,mul_zero,mul_one,add_zero,zero_add]
    simp only [pow_zero,one_mul]
    change U (C z) - (∑ i, Interpolation.barycentric c i*φ i (coord (c i) (C z)))=_
    unfold W
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [shape,coord_eq,hz i ht]
  obtain ⟨_,_,_,rr⟩ := kernel_fit_chart he hes c hb hU φ V hV shape 0
  have cap : Carries (centerHeight B e) e s h 0 (characteristicH c (U-kernel c φ)) H := by
    filter_upwards [proj,rr] with z hz hr ht
    exact (hr ht).2.2.trans (hz ht)
  have nz : ¬ ∀ᶠ a in 𝓝 (0:ℝ), H (0,a)=0 := by
    intro eq
    have e0 := (AnalyticOnNhd.eval_polynomial (𝕜:=ℝ) P).eq_of_eventuallyEq
      analyticOnNhd_const (face.symm.trans eq)
    exact hP (Polynomial.funext (fun a=>by simpa using congrFun e0 a))
  obtain ⟨S,hS,carry,zero,top⟩ := raw_fit_weight he hes c hsp hsp0 hB (reg 0) hH
    (rr.mono (fun z hz ht=>(hz ht).1.sub (hz ht).2.1)) (unscaled 0) cap nz jets
  have localFace := raw_boundary_primitive (hS.comp (analyticAt_const.prod analyticAt_id)) zero (top.trans face)
  obtain ⟨G,allG⟩ := continue_polynomial_profile _ _ reg hS (by
    filter_upwards [unscaled 0,carry] with z old new ht
    exact (by simpa using (old ht).symm.trans (new ht))) localFace
  refine ⟨G,fun a=>⟨(allG a).1,(allG a).2.1,?_⟩⟩
  filter_upwards [unscaled a,(allG a).2.2] with z old new ht
  simpa only [pow_zero,one_mul] using (old ht).trans (by simpa using new)

end MixedLoewner.Characteristic
