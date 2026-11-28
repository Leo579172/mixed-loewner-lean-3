import MixedLoewner.AngularBottom

/-! On every nonconstant real analytic arc emanating from the origin, the
potential and its radial derivative have the same sign at radial critical
points where the gradient is nonzero. The condition is pointwise along the arc. -/
noncomputable section
open Filter Set Complex
open scoped Topology
namespace MixedLoewner.Analytic.Gradient

private theorem analytic_deriv_sign {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hz : f 0=0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < f t * deriv f t ∨ f t=0 ∧ deriv f t=0 := by
  by_cases flat : hf.order=⊤
  · have e : f =ᶠ[𝓝 0] 0 := hf.order_eq_top_iff.mp flat
    filter_upwards [e.filter_mono nhdsWithin_le_nhds,e.deriv.filter_mono nhdsWithin_le_nhds] with t ht hd
    exact Or.inr ⟨ht,by simpa using hd⟩
  · obtain ⟨g⟩ := Crossings.exists_scalar_jet hf flat
    have rec : deriv f =ᶠ[𝓝 0] deriv f+(0:ℝ → ℝ)*f := by simp
    obtain ⟨b,be,bu⟩ := Crossings.bottom_scalarJet g hz analyticAt_const rec
    have hu : 0 < g.unit 0 * b.unit 0 := by
      rw [bu,mul_left_comm,← sq]
      exact mul_pos (Nat.cast_pos.mpr (by omega)) (sq_pos_of_ne_zero g.nonzero)
    have hU := (g.regular.continuousAt.mul b.regular.continuousAt).eventually (eventually_gt_nhds hu)
    filter_upwards [g.expansion.filter_mono nhdsWithin_le_nhds,
      b.expansion.filter_mono nhdsWithin_le_nhds,hU.filter_mono nhdsWithin_le_nhds,
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t)] with t he hd hv ht
    left; rw [he,hd,sub_zero]
    change 0 < g.unit t*b.unit t at hv
    calc
      0 < (t^g.order * t^b.order) * (g.unit t*b.unit t) :=
        mul_pos (mul_pos (pow_pos ht _) (pow_pos ht _)) hv
      _ = _ := by ring

private theorem coordinates (D : ℂ →L[ℝ] ℝ) (w : ℂ) :
    D w = w.re*D 1+w.im*D I := by
  have e : w.re • (1:ℂ)+w.im • I=w := by simp [Complex.real_smul]
  simpa only [map_add,map_smul,smul_eq_mul] using congrArg D e.symm

/-- The standard two-dimensional radial and tangential decomposition of a
real covector, with no division at the origin. -/
theorem radial_covector (D : ℂ →L[ℝ] ℝ) (z w : ℂ) (crit : D (I*z)=0) :
    (z.re^2+z.im^2)*D w = (w.re*z.re+w.im*z.im)*D z := by
  rw [coordinates D (I*z),Complex.mul_re,Complex.mul_im] at crit
  simp only [I_re,I_im,zero_mul,one_mul,zero_sub,zero_add] at crit
  rw [coordinates D w,coordinates D z]
  linear_combination (w.im*z.re-w.re*z.im)*crit

theorem arc_critical_sign {u : ℂ → ℝ} {γ : ℝ → ℂ} (hu : AnalyticAt ℝ u 0)
    (hc : AnalyticAt ℝ γ 0) (h0 : γ 0 = 0) (hn : ∀ᶠ t : ℝ in 𝓝[>] 0, γ t ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, fderiv ℝ u (γ t) (I*γ t)=0 → fderiv ℝ u (γ t) (γ t)≠0 →
      0 < (u (γ t)-u 0)*fderiv ℝ u (γ t) (γ t) := by
  let v (t : ℝ) := u (γ t)-u 0
  let g (t : ℝ) := (γ t).re^2+(γ t).im^2
  have hv : AnalyticAt ℝ v 0 := (hu.comp_of_eq hc h0).fun_sub analyticAt_const
  have hg : AnalyticAt ℝ g 0 :=
    (((reCLM.analyticAt _).comp hc).pow 2).fun_add (((imCLM.analyticAt _).comp hc).pow 2)
  have v0 : v 0=0 := by simp [v,h0]
  have g0 : g 0=0 := by simp [g,h0]
  have ht : Tendsto γ (𝓝 0) (𝓝 0) := h0 ▸ hc.continuousAt.tendsto
  filter_upwards [analytic_deriv_sign hv v0,analytic_deriv_sign hg g0,hn,
    hc.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (ht.eventually hu.eventually_analyticAt).filter_mono nhdsWithin_le_nhds] with t hV hG hγ cT uT
  let D := fderiv ℝ u (γ t)
  let w := deriv γ t
  have dv : deriv v t = D w := ((uT.differentiableAt.hasFDerivAt.comp_hasDerivAt t
    cT.differentiableAt.hasDerivAt).sub_const (u 0)).deriv
  have hre := reCLM.hasFDerivAt.comp_hasDerivAt t cT.differentiableAt.hasDerivAt
  have him := imCLM.hasFDerivAt.comp_hasDerivAt t cT.differentiableAt.hasDerivAt
  have dg : deriv g t = 2*(w.re*(γ t).re + w.im*(γ t).im) := by
    have hh := ((hre.pow 2).add (him.pow 2)).deriv
    change deriv (fun x => (γ x).re^2 + (γ x).im^2) t = _
    exact hh.trans (by simp [w]; ring)
  have gpos : 0 < g t := by
    change 0 < (γ t).re^2+(γ t).im^2
    simpa [Complex.normSq_apply,pow_two] using Complex.normSq_pos.mpr hγ
  have dgpos : 0 < deriv g t := by
    rcases hG with hh|hh
    · exact pos_of_mul_pos_right hh gpos.le
    · exact False.elim (gpos.ne' hh.1)
  intro crit nz
  have H := radial_covector D (γ t) w crit
  change g t * D w = _ at H
  have e : 2*g t*deriv v t=deriv g t*D (γ t) := by rw [dv,dg]; linear_combination 2*H
  have dnv : deriv v t ≠ 0 := by
    intro e0; rw [e0,mul_zero] at e; exact (mul_ne_zero dgpos.ne' nz) e.symm
  have hpd : 0 < v t*deriv v t := hV.resolve_right (fun hh => dnv hh.2)
  change 0 < v t * D (γ t)
  apply pos_of_mul_pos_right (a:=deriv g t) _ dgpos.le
  calc
    0 < 2*g t*(v t*deriv v t) := mul_pos (mul_pos (by norm_num) gpos) hpd
    _ = deriv g t*(v t*D (γ t)) := by linear_combination (v t)*e

end MixedLoewner.Analytic.Gradient
