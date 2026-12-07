import MixedLoewner.AngularPolynomialKernel
import MixedLoewner.TruncatedPositivePrefix

/-! # Every rotated slope polynomial remains in the physical kernel -/
noncomputable section
open Polynomial Complex Filter
open scoped Topology
namespace MixedLoewner.SlopeOperator
open AngularSubresultant Analytic

/-- The common angular kernel is killed by the original mixed operator on
the actual unit circle. -/
theorem mixed_circle_zero_of_angular_common (b : ℂ) (bs : List ℂ)
    (hb : ∀ a∈b::bs, ‖a‖<1) (m : ℕ)
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin (m+(b::bs).length) => ℂ) ℝ)
    (hP : angularInput P ∈ commonKernel bs.length
      (normalizedPolarRows (b::bs) m).1 (angularCompanion (b::bs) m)) :
    ∀ t, mixed (b::bs) (inputDiagonal P) (angle t) = 0 := by
  let R := normalizedPolarRows (b::bs) m
  let K := angularKappa (b::bs) m
  have pad : R.2 = scale K (delay (angularCompanion (b::bs) m)) := by
    funext j t
    cases j with
    | zero =>
      change (normalizedPolarRows (b::bs) m).2 0 t = K t*0
      rw [(normalizedPolar_head (b::bs) hb m).2]
      simp
    | succ j =>
      change R.2 (j+1) t = K t*(R.2 (j+1) t/K t)
      have hn : K t ≠ 0 := (angularKappa_pos_all_degrees b bs hb m t).ne'
      field_simp [hn]
  have hR2 : applyRow (b::bs).length R.2 (angularInput P) = 0 := by
    rw [pad,applyRow_scale]
    change K * applyRow (bs.length+1) (delay (angularCompanion (b::bs) m)) (angularInput P) = 0
    rw [applyRow_delay,hP.2.2,mul_zero]
  intro t
  have action := normalizedPolar_action (b::bs) m (hP.1.1 t)
  dsimp only at action
  change applyRow (bs.length+1) (normalizedPolarRows (b::bs) m).1 (angularInput P) t = _ ∧
    applyRow (b::bs).length R.2 (angularInput P) t = _ at action
  rw [hP.1.2] at action
  change 0 = _ ∧ applyRow (b::bs).length R.2 (angularInput P) t = _ at action
  rw [hR2] at action
  have hzero : polarApply (b::bs) m (fun u => (angularInput P u:ℂ)) t /
      angularPrincipal (b::bs) (angle t) = 0 := by
    apply Complex.ext
    · simpa using action.1.symm
    · simpa using action.2.symm
  have hz := (div_eq_zero_iff.mp hzero).resolve_right (angularPrincipal_ne (b::bs) hb t)
  rw [diagonalAgreement (b::bs) m P t]
  exact hz

/-- Rotating the coordinates changes the admissible factors as in the paper,
and the resulting affine polynomial is still annihilated by its mixed slope
operator. Only vanishing of the original output on the circle is required. -/
theorem inputSlope_kernel_of_mixed_circle_zero (bs : List ℂ)
    (hb : ∀ b∈bs, ‖b‖<1) (m : ℕ)
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin (m+bs.length) => ℂ) ℝ)
    (hzero : ∀ t, mixed bs (inputDiagonal P) (angle t) = 0) (c : ℝ) :
    LA bs.length (m+1) (slopeSymbol (rotateFactors (angle c) bs))
      ((inputSlope P (angle c)).map ofRealHom) = 0 := by
  let u := angle c
  let lr := rotateFactors u bs
  have hu : ‖u‖=1 := angle_norm c
  have hr : ∀ b∈lr, ‖b‖<1 := rotateFactors_admissible u hu bs hb
  have hlen : lr.length=bs.length := by simp [lr,rotateFactors]
  have heval (t : ℝ) :
      (LA bs.length (m+1) (slopeSymbol lr) ((inputSlope P u).map ofRealHom)).eval (t:ℂ)=0 := by
    let θ := Real.arctan t
    have hcos : Real.cos θ ≠ 0 := (Real.cos_arctan_pos t).ne'
    have hin : (fun z => inputDiagonal P (u*z)) =ᶠ[𝓝 (angle θ)]
        homogeneous (m+lr.length) ((inputSlope P u).map ofRealHom) := by
      filter_upwards [continuous_re.continuousAt.tendsto.eventually_ne hcos] with z hz
      rw [hlen]
      exact inputSlope_chart P u hz
    have hrot := mixed_rotation u hu bs (z:=angle θ) (inputDiagonal_analytic P (u*angle θ))
    have hmix : mixed lr (fun z => inputDiagonal P (u*z)) (angle θ) = 0 := by
      rw [hrot]
      have hz := hzero (c+θ)
      rw [angle_add] at hz
      change mixed bs (inputDiagonal P) (u*angle θ)=0 at hz
      rw [hz,mul_zero]
    have hout := normalized_output_in_angle lr hr m ((inputSlope P u).map ofRealHom) θ hcos
    rw [←(mixed_germ_congr lr hin).self_of_nhds,hmix,zero_div,hlen,
      show Real.tan θ=t from Real.tan_arctan t] at hout
    have hfactor : (((speed θ^bs.length * Real.cos θ^(m+bs.length) : ℝ):ℂ)) ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      exact mul_ne_zero (pow_ne_zero _ (speed_pos hcos).ne') (pow_ne_zero _ hcos)
    have hz := (mul_eq_zero.mp hout.symm).resolve_left hfactor
    exact (div_eq_zero_iff.mp hz).resolve_right (slopeSymbol_ne_upper lr hr (t:ℂ) (by simp))
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
  rintro _ ⟨t,rfl⟩
  simpa only [Polynomial.eval_zero] using heval t

end MixedLoewner.SlopeOperator
