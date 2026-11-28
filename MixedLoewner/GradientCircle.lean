import MixedLoewner.GradientFrame
import MixedLoewner.AnalyticFiniteReduction

/-! # The one-factor winding bound from radial alignment on critical points -/
noncomputable section
open Set Filter Real Complex Metric
open scoped Topology BigOperators ComplexConjugate
namespace MixedLoewner.Analytic.Gradient
open MixedLoewner.Crossings

theorem analytic_apply {u : ℂ → ℝ} {v : ℂ → ℂ} {z : ℂ}
    (hu : AnalyticAt ℝ u z) (hv : AnalyticAt ℝ v z) :
    AnalyticAt ℝ (fun w => fderiv ℝ u w (v w)) z :=
  ((ContinuousLinearMap.apply ℝ ℝ : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ).analyticAt_bilinear _).comp (hv.prod hu.fderiv)

theorem analytic_pair {h j : ℂ → ℝ} {z : ℂ} (hh : AnalyticAt ℝ h z) (hj : AnalyticAt ℝ j z) :
    AnalyticAt ℝ (fun w => (⟨h w,j w⟩ : ℂ)) z := by
  simp_rw [Complex.mk_eq_add_mul_I]
  exact ((ofRealCLM.analyticAt _).comp hh).add (((ofRealCLM.analyticAt _).comp hj).mul analyticAt_const)

/-- Replacing the radial derivative by the actual potential difference preserves
the rotating-frame winding on a regular circle. -/
theorem gradient_value_winding {u : ℂ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : AnalyticOnNhd ℝ u (sphere 0 r))
    (hsign : ∀ z ∈ sphere 0 r, angularD u z = 0 → 0 < (u z-u 0)*radialD u z)
    {k : ℤ} (hw : circleWinding (dz (asComplex u)) r k) :
    circleWinding (fun z => (⟨u z-u 0,-angularD u z⟩:ℂ)) r (1+k) := by
  let Z := circleMap (0:ℂ) r
  have hZ (t : ℝ) : Z t ∈ sphere (0:ℂ) r := circleMap_mem_sphere _ hr.le t
  have hrD (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) : AnalyticAt ℝ (radialD u) z := analytic_apply (ha z hz) analyticAt_id
  have htD (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) : AnalyticAt ℝ (angularD u) z :=
    analytic_apply (ha z hz) (analyticAt_const.mul analyticAt_id)
  let H (s : ℝ) (z : ℂ) : ℂ := ⟨(1-s)*radialD u z+s*(u z-u 0),-angularD u z⟩
  have cH : ContinuousOn (Function.uncurry H) (Icc 0 1 ×ˢ sphere (0:ℂ) r) := by
    rintro ⟨s,z⟩ ⟨_,hz⟩
    have pR : ContinuousAt (fun p : ℝ × ℂ => radialD u p.2) (s,z) := ContinuousAt.comp (g:=radialD u) (f:=Prod.snd) (x:=(s,z)) (hrD z hz).continuousAt continuous_snd.continuousAt
    have pU : ContinuousAt (fun p : ℝ × ℂ => u p.2) (s,z) := ContinuousAt.comp (g:=u) (f:=Prod.snd) (x:=(s,z)) (ha z hz).continuousAt continuous_snd.continuousAt
    have t1 : ContinuousAt (fun p : ℝ × ℂ => (1-p.1)*radialD u p.2+p.1*(u p.2-u 0)) (s,z) :=
      ((continuousAt_const.sub continuous_fst.continuousAt).mul pR).add
        (continuous_fst.continuousAt.mul (pU.sub continuousAt_const))
    have t2 : ContinuousAt (fun p : ℝ × ℂ => -angularD u p.2) (s,z) := (ContinuousAt.comp (g:=angularD u) (f:=Prod.snd) (x:=(s,z)) (htD z hz).continuousAt continuous_snd.continuousAt).neg
    change ContinuousWithinAt (fun p : ℝ × ℂ => (⟨_,_⟩ : ℂ)) _ (s,z)
    simp_rw [Complex.mk_eq_add_mul_I]
    exact ((continuous_ofReal.continuousAt.comp t1).add ((continuous_ofReal.continuousAt.comp t2).mul continuousAt_const)).continuousWithinAt
  have hH (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (z : ℂ) (hz : z ∈ sphere 0 r) : H s z ≠ 0 := by
    intro e
    have t := congrArg Complex.im e
    have a := congrArg Complex.re e
    simp only [H,Complex.zero_im,Complex.zero_re,neg_eq_zero] at t a
    have sign := hsign z hz t
    rcases mul_pos_iff.mp sign with hh | hh
    · by_cases hp : 0<s
      · nlinarith [mul_pos hp hh.1,mul_nonneg (sub_nonneg.mpr hs.2) hh.2.le]
      · have es : s=0 := le_antisymm (le_of_not_gt hp) hs.1
        simp [es] at a; exact hh.2.ne' a
    · by_cases hp : 0<s
      · nlinarith [mul_neg_of_pos_of_neg hp hh.1,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) hh.2.le]
      · have es : s=0 := le_antisymm (le_of_not_gt hp) hs.1
        simp [es] at a; exact hh.2.ne a
  have hzW : circleWinding (fun z : ℂ => z) r 1 := by simpa using circleWinding_zpow hr 1
  have pol := circleWinding_const_mul (by norm_num : (2:ℂ) ≠ 0) (circleWinding_mul hzW hw)
  have hstart : circleWinding (H 0) r (1+k) := (circleWinding_congr_on (fun t => by
    simpa [H] using polar_gradient (ha (Z t) (hZ t)).differentiableAt)).mp pol
  have hinv := (circleWinding_iff_of_homotopy hr cH hH (1+k)).mp hstart
  apply (circleWinding_congr_on (fun _ => by simp [H])).mp hinv

/-- At each radius it suffices to know the derivative sign at angular
critical points. The seam may itself lie on the critical level of u. -/
theorem gradient_circle_bound {u : ℂ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : AnalyticOnNhd ℝ u (sphere 0 r))
    (hsign : ∀ z ∈ sphere 0 r, angularD u z = 0 → 0 < (u z-u 0)*radialD u z)
    {k : ℤ} (hw : circleWinding (dz (asComplex u)) r k) : -1 ≤ k := by
  let Z := circleMap (0:ℂ) r
  have hZ (t : ℝ) : Z t ∈ sphere (0:ℂ) r := circleMap_mem_sphere _ hr.le t
  have htD (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) : AnalyticAt ℝ (angularD u) z :=
    analytic_apply (ha z hz) (analyticAt_const.mul analyticAt_id)
  let F (δ : ℝ) (z : ℂ) : ℂ := ⟨u z-u 0-δ,-angularD u z⟩
  have cf (δ : ℝ) (z : ℂ) (hz : z ∈ sphere 0 r) : AnalyticAt ℝ (F δ) z :=
    analytic_pair (((ha z hz).sub analyticAt_const).sub analyticAt_const) (htD z hz).neg
  have nz (z : ℂ) (hz : z ∈ sphere 0 r) : F 0 z ≠ 0 := by
    intro e
    have a := congrArg Complex.im e
    have b := congrArg Complex.re e
    simp only [F,Complex.zero_im,Complex.zero_re,neg_eq_zero,sub_zero] at a b
    have hh := hsign z hz a
    rw [b,zero_mul] at hh
    exact (lt_irrefl _ hh)
  have hw₀ : circleWinding (F 0) r (1+k) := by simpa [F] using gradient_value_winding hr ha hsign hw
  obtain ⟨c,hc,small⟩ := sphere_lower hr (fun z hz => (cf 0 z hz).continuousAt.continuousWithinAt)
    (fun z hz => nz z (by simpa using hz))
  let δ := if u (Z 0)-u 0 = 0 then c/2 else 0
  have dsmall : |δ| < c := by dsimp [δ]; split_ifs <;> simp [abs_of_pos (half_pos hc),half_lt_self hc,hc]
  have edge : u (Z 0)-u 0-δ ≠ 0 := by dsimp [δ]; split_ifs with e <;> simp [e,ne_of_gt hc]
  have cont (s : ℝ) : Continuous (fun t : ℝ => F s (Z t)) := continuous_iff_continuousAt.mpr fun t =>
    (cf s _ (hZ t)).continuousAt.comp (analytic_circleMap r t).continuousAt
  have hwδ := (circleWinding_iff_of_close (cont 0) (cont δ) (fun t => by
    have sub : F δ (Z t) - F 0 (Z t) = -(δ:ℂ) := by apply Complex.ext <;> simp [F]
    rw [sub,norm_neg,Complex.norm_real,Real.norm_eq_abs]
    exact dsmall.trans_le (small (Z t) (by simpa only [Metric.mem_sphere,dist_zero_right] using hZ t)))).mp hw₀
  obtain ⟨X,_,ec⟩ := winding_of_value_derivative (g := fun t : ℝ => F δ (Z t))
    (h:=fun t => u (Z t)-u 0-δ) (fun t _ => (cf δ _ (hZ t)).comp (analytic_circleMap r t)) (fun _ => rfl)
    (fun t _ => by simp only [F,deriv_sub_const]; rw [deriv_circle_value (ha _ (hZ t)).differentiableAt]) edge
    (by simpa only [Z,(periodic_circleMap 0 r).eq] using edge) hwδ
  omega

end MixedLoewner.Analytic.Gradient
