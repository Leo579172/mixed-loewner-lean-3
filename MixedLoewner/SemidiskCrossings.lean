import MixedLoewner.RealDiameter

/-! # Upper zeros and signed crossings of the actual real diameter

If f has no real zero on the diameter and its restriction to the boundary
circle is strictly closer to z^m than z^m is to zero, the signed charge D
on the diameter is exactly m−2n, where n is the analytic upper-root count.
All real projection zeros, crossing signs, and multiplicities in this identity
come from f itself. Multiple real projection zeros are allowed.
-/
noncomputable section
open Complex Set Metric Filter Real MixedLoewner.Crossings
open scoped BigOperators Topology
namespace MixedLoewner.Analytic

private theorem halfTurn_upper {v : ℝ → ℝ} (m : ℕ) (hv : ContinuousOn v (Icc 0 π))
    (hcos : ∀ t ∈ Icc 0 π, 0 < Real.cos (v t - (m:ℝ)*t)) :
    ⌊v π / π + 1/2⌋ - ⌊v 0 / π + 1/2⌋ = (m:ℤ) := by
  let θ (t : ℝ) := v t - (m:ℝ)*t
  let f (t : ℝ) := Complex.exp ((θ t:ℂ)*I)
  have hθ : ContinuousOn θ (Icc 0 π) := hv.sub (continuousOn_const.mul continuousOn_id)
  have l : Lift f θ 0 π :=
    ⟨hθ, fun t _ => ⟨Complex.exp_ne_zero _,by simp [f]⟩⟩
  have seg : Segments f 0 π 0 := by
    apply Segments.regular Real.pi_pos.le le_rfl _ (.nil _)
    intro t ht
    have h := (hcos t ht).ne'
    have hre (y : ℝ) : (Complex.exp ((y:ℂ)*I)).re = Real.cos y := by
      rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
      simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
    change (Complex.exp (((θ t):ℂ)*I)).re ≠ 0
    rw [hre]
    exact h
  have hh := seg.count l
  change (0:ℤ) = ⌊θ 0/π+1/2⌋ - ⌊θ π/π+1/2⌋ at hh
  have hed : θ π/π+1/2 = v π/π+1/2 - ((m:ℤ):ℝ) := by
    dsimp [θ]
    push_cast
    field_simp
    ring
  rw [hed,Int.floor_sub_intCast] at hh
  simp only [θ,mul_zero,sub_zero] at hh
  omega

private theorem ratio_positive {a b : ℂ} (h : ‖b-a‖ < ‖a‖) : 0 < (b/a).re := by
  have ha : a ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt h)
  have hq : ‖b/a-1‖ < 1 := by
    rw [← div_self ha,←sub_div,norm_div]
    exact (div_lt_one (norm_pos_iff.mpr ha)).mpr h
  have hh := (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hq)).1
  simp only [sub_re,one_re] at hh
  linarith

private theorem rotated_upper_cos {f : ℂ → ℂ} {v : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (m : ℕ)
    (hv : ∀ t ∈ Icc 0 (2*π), let b := f (upperCollapse (circleMap (0:ℂ) r t))
      b ≠ 0 ∧ b = (‖b‖:ℂ)*Complex.exp ((v t:ℂ)*I))
    (hm : ∀ w : ℂ, ‖w‖ = r → ‖f w-w^m‖ < ‖w^m‖) :
    ∀ t ∈ Icc 0 π, 0 < Real.cos (v t-(m:ℝ)*t) := by
  intro t ht
  let w := circleMap (0:ℂ) r t
  have hwi : 0 ≤ w.im := by
    rw [show w.im = _ from circle_im r t]
    exact mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)
  have hb := hv t ⟨ht.1, by linarith [ht.2,Real.pi_pos]⟩
  change f (upperCollapse w) ≠ 0 ∧ f (upperCollapse w) = _ at hb
  rw [upperCollapse_of_nonneg hwi] at hb
  have hn : ‖w‖ = r := by simp [w,abs_of_pos hr]
  have hpos := ratio_positive (hm w hn)
  have heq : f w/w^m = ((‖f w‖/r^m : ℝ):ℂ) * Complex.exp (((v t - (m:ℝ)*t : ℝ):ℂ)*I) := by
    calc
      _ = ((‖f w‖:ℝ):ℂ)*Complex.exp ((v t:ℂ)*I) /
          ((r:ℂ)*Complex.exp ((t:ℂ)*I))^m := congrArg₂ (· / ·) hb.2 (by simp [w,circleMap_zero])
      _ = _ := by
        push_cast
        rw [sub_mul,Complex.exp_sub,mul_assoc (m:ℂ) (t:ℂ) I,Complex.exp_nat_mul]
        rw [mul_pow]
        ring
  rw [heq,Complex.re_ofReal_mul,Complex.exp_mul_I] at hpos
  simp only [←Complex.ofReal_sin,←Complex.ofReal_cos,Complex.add_re,Complex.ofReal_re,
    Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,
    sub_zero,add_zero] at hpos
  exact pos_of_mul_pos_right hpos (div_nonneg (norm_nonneg _) (pow_nonneg hr.le _))

theorem semidisk_charge_identity {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (m : ℕ)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (hd : ∀ t : ℝ, |t| ≤ r → f t ≠ 0)
    (hm : ∀ w : ℂ, ‖w‖ = r → ‖f w - w^m‖ < ‖w^m‖) :
    ∃ S : Finset ℝ, (∀ t : ℝ, t ∈ S ↔ t ∈ Ioo (-r) r ∧ (f t).re = 0) ∧
      ∑ t ∈ S, crossingCharge (fun x : ℝ => f x) t = (m:ℤ)-2*(upperSemidiskCount f r:ℤ) := by
  have hb (w : ℂ) (hw : ‖w‖ = r) : f w ≠ 0 := by
    intro h
    have hh := hm w hw
    simp [h] at hh
  have ends {t : ℝ} (ht : |t| = r) : (f (t:ℂ)).re ≠ 0 := by
    have hh := ratio_positive (hm (t:ℂ) (by simpa using ht))
    intro h
    rw [←Complex.ofReal_pow] at hh
    simp only [Complex.div_re, h, Complex.ofReal_im, mul_zero, zero_mul, zero_div, zero_add, lt_self_iff_false] at hh
  have hleft := ends (show |-r| = r by simp [abs_of_pos hr])
  have hright := ends (abs_of_pos hr)
  obtain ⟨S,hS⟩ := first_real_projection_zeros hr hf hright
  refine ⟨S,hS,?_⟩
  have cw := upper_semidisk_winding hr hf hb hd
  obtain ⟨v,hvc,hv,hend⟩ := cw
  have hdiam := restriction_to_diameter hr hvc hv
  have hc : ContinuousOn (fun x : ℝ => f x) (Icc (-r) r) :=
    hf.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun t ht => by simpa using abs_le.mpr ht)
  have ds := (segments_of_finite_zeros _ S (show -r ≤ r by linarith) hc
    (fun t ht => hd t (abs_le.mpr ht)) hleft hright hS).count hdiam
  change _ = ⌊v (lowerAngle r (-r))/π+1/2⌋ - ⌊v (lowerAngle r r)/π+1/2⌋ at ds
  rw [lowerAngle_left hr,lowerAngle_right hr] at ds
  have arc := halfTurn_upper m (hvc.mono (Icc_subset_Icc le_rfl (by linarith [Real.pi_pos])))
    (rotated_upper_cos hr m hv hm)
  have he : v (2*π)/π+1/2 = (v 0/π+1/2)+((2*(upperSemidiskCount f r : ℤ):ℤ):ℝ) := by
    push_cast
    push_cast at hend
    field_simp
    nlinarith
  rw [he,Int.floor_add_intCast] at ds
  omega

end MixedLoewner.Analytic
