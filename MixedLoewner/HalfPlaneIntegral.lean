import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # A decaying holomorphic integral over the boundary of a half-plane

The proof uses expanding rectangles in the lower half-plane. The bottom
and vertical sides have total length 4T, while their distance from the
origin is at least T, so the remaining boundary contribution tends to zero.
-/
noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology Interval
namespace MixedLoewner.HalfPlane

private theorem re_sq_le_norm_sq (z : ℂ) : z.re^2≤‖z‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  nlinarith [sq_nonneg z.im]

private theorem im_sq_le_norm_sq (z : ℂ) : z.im^2≤‖z‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  nlinarith [sq_nonneg z.re]

/-- Quadratic decay on the closed lower half-plane implies integrability
of the real trace and vanishing of its complex integral. -/
theorem integral_real_eq_zero {f : ℂ → ℂ} {C : ℝ}
    (hol : ∀ z : ℂ, z.im≤0 → DifferentiableAt ℂ f z)
    (decay : ∀ z : ℂ, z.im≤0 → ‖f z‖≤C/(1+‖z‖^2)) :
    Integrable (fun x : ℝ => f x) ∧ (∫ x : ℝ, f x)=0 := by
  have hC : 0≤C := by
    have h := decay 0 (by simp)
    simp only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero,div_one] at h
    exact (norm_nonneg _).trans h
  have cont : Continuous (fun x : ℝ => f x) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (hol x (by simp)).continuousAt.comp Complex.continuous_ofReal.continuousAt
  have integrable : Integrable (fun x : ℝ => f x) := by
    apply (integrable_inv_one_add_sq.const_mul C).mono' cont.aestronglyMeasurable
    filter_upwards with x
    have h := decay x (by simp)
    simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs,div_eq_mul_inv] using h
  refine ⟨integrable,?_⟩
  have edge (T : ℝ) (hT : 0<T) (z : ℂ) (hz : z.im≤0) (dist : T^2≤‖z‖^2) :
      ‖f z‖≤C/T^2 := by
    apply (decay z hz).trans
    exact div_le_div_of_nonneg_left hC (sq_pos_of_pos hT) (by nlinarith [sq_nonneg ‖z‖])
  have rect (T : ℝ) (hT : 0<T) :
      (∫ x : ℝ in -T..T, f x) =
      (∫ x : ℝ in -T..T, f ((x:ℂ)+(-T:ℝ)*I)) +
      I*(∫ y : ℝ in -T..0, f ((T:ℂ)+y*I)) -
      I*(∫ y : ℝ in -T..0, f ((-T:ℝ)+y*I)) := by
    have eq := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨-T,-T⟩ ⟨T,0⟩ (by
      intro z hz
      apply (hol z ?_).differentiableWithinAt
      have him : z.im∈Set.uIcc (-T) 0 := hz.2
      rw [Set.uIcc_of_le (by linarith)] at him
      exact him.2)
    simp only [ofReal_zero,zero_mul,add_zero,Algebra.id.smul_eq_mul] at eq
    linear_combination -eq
  have bounded (T : ℝ) (hT : 0<T) : ‖∫ x : ℝ in -T..T, f x‖≤4*C/T := by
    have bottom : ‖∫ x : ℝ in -T..T, f ((x:ℂ)+(-T:ℝ)*I)‖≤(C/T^2)*(2*T) := by
      have bound := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := -T) (b := T) (C := C/T^2) (f := fun x : ℝ => f ((x:ℂ)+(-T:ℝ)*I)) (by
          intro x hx
          apply edge T hT _ (by simp; linarith)
          simpa using im_sq_le_norm_sq ((x:ℂ)+(-T:ℝ)*I))
      simpa only [sub_neg_eq_add,←two_mul,abs_of_nonneg (by linarith : (0:ℝ)≤2*T)] using bound
    have side (u : ℝ) (hu : u^2=T^2) :
        ‖∫ y : ℝ in -T..0, f ((u:ℂ)+y*I)‖≤(C/T^2)*T := by
      have bound := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := -T) (b := 0) (C := C/T^2) (f := fun y : ℝ => f ((u:ℂ)+y*I)) (by
          intro y hy
          have hy' : y≤0 := by
            rw [Set.uIoc_of_le (by linarith)] at hy
            exact hy.2
          apply edge T hT _ (by simpa using hy')
          simpa only [add_re,mul_re,ofReal_re,ofReal_im,I_re,I_im,mul_zero,mul_one,sub_zero,zero_mul,add_zero,hu]
            using re_sq_le_norm_sq ((u:ℂ)+y*I))
      simpa only [zero_sub,neg_neg,abs_of_pos hT] using bound
    have right := side T rfl
    have left := side (-T) (by ring)
    rw [rect T hT]
    calc
      _ ≤ (‖∫ x : ℝ in -T..T, f ((x:ℂ)+(-T:ℝ)*I)‖+
          ‖I*(∫ y : ℝ in -T..0, f ((T:ℂ)+y*I))‖)+
          ‖I*(∫ y : ℝ in -T..0, f ((-T:ℝ)+y*I))‖ :=
        (norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _ ≤ (C/T^2)*(2*T)+(C/T^2)*T+(C/T^2)*T := by
        simp only [norm_mul,norm_I,one_mul]
        exact add_le_add (add_le_add bottom right) left
      _ = 4*C/T := by field_simp; ring
  have zero : Tendsto (fun T : ℝ => ∫ x : ℝ in -T..T, f x) atTop (𝓝 0) := by
    apply squeeze_zero_norm'
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
      exact bounded T hT
    · simpa only [mul_zero,div_eq_mul_inv] using
        (tendsto_const_nhds.mul (tendsto_inv_atTop_zero : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0)))
  exact tendsto_nhds_unique (intervalIntegral_tendsto_integral integrable tendsto_neg_atTop_atBot tendsto_id) zero

end MixedLoewner.HalfPlane
