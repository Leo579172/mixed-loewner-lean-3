import MixedLoewner.LeadingTerm
import MixedLoewner.LaurentWinding

/-! # The local degree of an invertible real-linear factor on a translated disk -/
noncomputable section
open Complex Set Filter Asymptotics
open scoped ComplexConjugate Topology
namespace MixedLoewner.Analytic

/-- The real determinant is the difference of the squared moduli of the two
complex Wirtinger modes of the linear map. -/
theorem realLinear_det_wirtinger (L : ℂ →L[ℝ] ℂ) :
    LinearMap.det L.toLinearMap = ‖dz L 0‖^2-‖dbar L 0‖^2 := by
  have base : LinearMap.det L.toLinearMap = (L 1).re*(L I).im-(L I).re*(L 1).im := by
    rw [←LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
  rw [base,←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq]
  simp [dz,dbar,L.fderiv,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im]
  ring

/-- A translated real-linear field winds once, with orientation given by the
sign of its real determinant, when the disk contains the center. -/
theorem winding_realLinear_translated {r : ℝ} {a : ℂ} (ha : ‖a‖<r)
    (L : ℂ →L[ℝ] ℂ) (hD : LinearMap.det L.toLinearMap ≠ 0) :
    circleWinding (fun z => L (z-a)) r (if 0<LinearMap.det L.toLinearMap then 1 else -1) := by
  let A := dz L 0
  let B := dbar L 0
  have eq (w : ℂ) : L w=A*w+B*conj w := by simpa only [L.fderiv] using fderiv_wirtinger L 0 w
  have det : LinearMap.det L.toLinearMap = ‖A‖^2-‖B‖^2 := realLinear_det_wirtinger L
  have hr := (norm_nonneg a).trans_lt ha
  have base : circleWinding (fun z : ℂ => z-a) r 1 := by
    simpa only [if_pos ha] using linear_circle_winding hr a ha.ne
  have c : Continuous (fun t : ℝ=>circleMap 0 r t-a) := (continuous_circleMap _ _).sub continuous_const
  have cz : Continuous (fun t : ℝ=>L (circleMap 0 r t-a)) := L.continuous.comp c
  have nz (t : ℝ) : circleMap 0 r t-a≠0 := by
    intro h
    have w := congrArg norm (sub_eq_zero.mp h)
    rw [norm_circleMap_zero,abs_of_pos hr] at w
    exact ha.ne w.symm
  split_ifs with pos
  · have dom : ‖B‖<‖A‖ := by nlinarith [norm_nonneg A,norm_nonneg B]
    have hA : A≠0 := norm_pos_iff.mp ((norm_nonneg B).trans_lt dom)
    apply (circleWinding_iff_of_close (f:=fun z=>A*(z-a)) (g:=fun z=>L (z-a))
      (continuous_const.mul c) cz ?_).mp (circleWinding_const_mul hA base)
    intro t
    dsimp only
    rw [eq]
    simp only [add_sub_cancel_left,norm_mul,norm_conj]
    exact mul_lt_mul_of_pos_right dom (norm_pos_iff.mpr (nz t))
  · have neg := lt_of_le_of_ne (not_lt.mp pos) hD
    have dom : ‖A‖<‖B‖ := by nlinarith [norm_nonneg A,norm_nonneg B]
    have hB : B≠0 := norm_pos_iff.mp ((norm_nonneg A).trans_lt dom)
    have cw := circleWinding_const_mul hB (circleWinding_conj base)
    apply (circleWinding_iff_of_close (f:=fun z=>B*conj (z-a)) (g:=fun z=>L (z-a))
      (continuous_const.mul (Complex.continuous_conj.comp c)) cz ?_).mp cw
    intro t
    dsimp only
    rw [eq]
    simp only [add_sub_cancel_right,norm_mul,norm_conj]
    exact mul_lt_mul_of_pos_right dom (norm_pos_iff.mpr (nz t))

/-- A nonsingular real-linear factor bounds the displacement from below. -/
theorem realLinear_lower_bound (L : ℂ →L[ℝ] ℂ) (hD : LinearMap.det L.toLinearMap ≠ 0) :
    ∃ c : ℝ, 0<c ∧ ∀ z : ℂ, c*‖z‖ ≤ ‖L z‖ := by
  let A := dz L 0
  let B := dbar L 0
  have det : LinearMap.det L.toLinearMap=‖A‖^2-‖B‖^2 := realLinear_det_wirtinger L
  have ne : ‖A‖≠‖B‖ := fun e=>hD (by simpa only [e,sub_self] using det)
  refine ⟨|‖A‖-‖B‖|,abs_pos.mpr (sub_ne_zero.mpr ne),fun z=>?_⟩
  have eq : L z=A*z+B*conj z := by simpa only [L.fderiv] using fderiv_wirtinger L 0 z
  have h := abs_norm_sub_norm_le (A*z) (-(B*conj z))
  simpa only [eq, norm_neg, norm_mul, norm_conj, ←sub_mul, abs_mul, abs_of_nonneg (norm_nonneg z),sub_neg_eq_add] using h

theorem linear_ne_zero_of_det {L : ℂ →L[ℝ] ℂ} (hD : LinearMap.det L.toLinearMap≠0)
    {z : ℂ} (hz : z≠0) : L z≠0 := by
  obtain ⟨c,hc,le⟩ := realLinear_lower_bound L hD
  exact norm_pos_iff.mp ((mul_pos hc (norm_pos_iff.mpr hz)).trans_le (le z))

/-- Dividing by the full real-linear first derivative removes a simple zero.
The denominator may contain both Wirtinger modes. -/
theorem tendsto_linear_quotient {f : ℂ→ℂ} {a : ℂ} {L : ℂ→L[ℝ]ℂ}
    (hf : HasFDerivAt f L a) (hz : f a=0) (hD : LinearMap.det L.toLinearMap ≠ 0) :
    Tendsto (fun z=>f z / L (z-a)) (𝓝[≠] a) (𝓝 1) := by
  obtain ⟨c,hc,le⟩ := realLinear_lower_bound L hD
  have err : (fun z=>f z - L (z-a)) =o[𝓝 a] (fun z=>z-a) := by
    simpa only [hz,sub_zero] using (hasFDerivAtFilter_iff_isLittleO.mp hf)
  have bound : (fun z : ℂ=>z-a) =O[𝓝 a] (fun z=>L (z-a)) := by
    apply isBigO_of_le' (c:=c⁻¹)
    intro z
    rw [←div_eq_inv_mul,le_div_iff₀ hc,mul_comm]
    exact le (z-a)
  have rem := (err.trans_isBigO bound).tendsto_div_nhds_zero.mono_left (nhdsWithin_le_nhds (s:={(a:ℂ)}ᶜ))
  have lim := rem.add (tendsto_const_nhds (x:=1) : Tendsto (fun _ : ℂ=>(1:ℂ)) (𝓝[≠] a) (𝓝 1))
  rw [zero_add] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin (s:=({a}ᶜ : Set ℂ))] with z h
  have ne := linear_ne_zero_of_det hD (sub_ne_zero.mpr (show z≠a from h))
  change (f z-L (z-a))/L (z-a)+1=f z/L (z-a)
  rw [sub_div,div_self ne]; ring

end MixedLoewner.Analytic
