import MixedLoewner.GradientPolynomial
import MixedLoewner.GradientCircular

/-! Uniform radial sign at angular-critical points for a real polynomial
potential with isolated gradient zero. -/
noncomputable section
open Complex Polynomial Filter Set
open scoped Topology
namespace MixedLoewner.Analytic.Gradient

theorem vertical_sign {u : ℂ → ℝ} (hu : AnalyticAt ℝ u 0) {s : ℝ} (hs : s*s=1) :
    ∀ᶠ z : ℂ in 𝓝 0, z.re=0 → 0<s*z.im → fderiv ℝ u z (I*z)=0 → fderiv ℝ u z z≠0 →
      0 < (u z-u 0)*fderiv ℝ u z z := by
  let γ (t : ℝ) : ℂ := ((s*t:ℝ):ℂ) * I
  have a : AnalyticAt ℝ γ 0 := ((ofRealCLM.analyticAt _).comp
    (analyticAt_const.fun_mul analyticAt_id)).fun_mul analyticAt_const
  have s0 : s≠0 := by intro h; simp [h] at hs
  have ne : ∀ᶠ t : ℝ in 𝓝[>] 0, γ t≠0 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
    exact mul_ne_zero (by exact_mod_cast mul_ne_zero s0 ht.ne') I_ne_zero
  have arc := arc_critical_sign hu a (show γ 0=0 by simp [γ]) ne
  have T : Tendsto (fun z : ℂ => s*z.im) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const.mul Complex.continuous_im).continuousAt (x:=(0:ℂ)).tendsto
  filter_upwards [T.eventually (eventually_nhdsWithin_iff.mp arc)] with z hz
  intro re0 hi
  have e : γ (s*z.im)=z := by
    apply Complex.ext <;> simp [γ,←mul_assoc,hs,re0]
  exact e ▸ hz hi

theorem radial_ne_of_dz {u : ℂ → ℝ} {z : ℂ} (hu : AnalyticAt ℝ u z)
    (hz : z≠0) (hn : dz (asComplex u) z ≠ 0) (hc : fderiv ℝ u z (I*z)=0) :
    fderiv ℝ u z z≠0 := by
  intro eq
  have hD (w : ℂ) : fderiv ℝ u z w=0 := by
    have h := radial_covector (fderiv ℝ u z) z w hc
    rw [eq,mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by simpa [Complex.normSq_apply,pow_two] using
      (Complex.normSq_pos.mpr hz).ne')
  apply hn
  have hc := (ofRealCLM.hasFDerivAt.comp z hu.differentiableAt.hasFDerivAt).fderiv
  change (fderiv ℝ (ofRealCLM ∘ u) z 1 - I*fderiv ℝ (ofRealCLM ∘ u) z I)/2=0
  rw [hc]; simp [hD]

theorem polynomial_critical_sign (ts : List (ℝ × ℕ × ℕ))
    (iso : IsolatedZero (dz (asComplex (polynomialInput ts)))) :
    ∀ᶠ z : ℂ in 𝓝[≠] 0, fderiv ℝ (polynomialInput ts) z (I*z)=0 →
      0 < (polynomialInput ts z-polynomialInput ts 0)*fderiv ℝ (polynomialInput ts) z z := by
  let u := polynomialInput ts
  let P := angularPolynomial ts
  have hu : AnalyticAt ℝ u 0 := polynomialInput_analyticAt ts _
  have cr (z : ℂ) : (P (z.re:ℂ)).eval (z.im:ℂ) = (fderiv ℝ u z (I*z):ℂ) := angularPolynomial_eval ts z
  obtain ⟨R,hR,notify⟩ := iso.2
  have inf : ∀ᶠ z : ℂ in 𝓝[≠] 0, fderiv ℝ u z (I*z)=0 → fderiv ℝ u z z≠0 := by
    have ball : ∀ᶠ z : ℂ in 𝓝 (0:ℂ), z ∈ Metric.ball 0 R := Metric.ball_mem_nhds _ hR
    filter_upwards [ball.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hb (nz : z≠0)
    exact radial_ne_of_dz (polynomialInput_analyticAt ts _) nz (notify _ (norm_pos_iff.mpr nz) (by simpa [Metric.mem_ball] using hb))
  by_cases flat : P =ᶠ[𝓝 0] 0
  · have co : Tendsto (fun z : ℂ => (z.re:ℂ)) (𝓝 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.comp Complex.continuous_re).continuousAt (x:=(0:ℂ)).tendsto
    have hc : ∀ᶠ z : ℂ in 𝓝 0, fderiv ℝ u z (I*z)=0 := by
      filter_upwards [co.eventually flat] with z e
      have eq := cr z
      rw [e] at eq; simpa using eq.symm
    filter_upwards [sign_when_tangential_flat hu hc,inf] with z h hz
    exact fun c => h (hz c)
  · obtain ⟨N,hN⟩ := angularPolynomial_bounded ts
    have pos := halfplane_critical_sign hu (s:=1) (by norm_num)
      (P:=P) (fun j => angularPolynomial_analytic ts j 0) (Eventually.of_forall hN) flat
      (fun z hc => by simp [cr,hc])
    have negP : ¬(fun x => P (-x)) =ᶠ[𝓝 (0:ℂ)] 0 := by
      intro h; apply flat
      have T : Tendsto (fun x : ℂ => -x) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.continuousAt (x:=(0:ℂ)).tendsto
      simpa using T.eventually h
    have neg := halfplane_critical_sign hu (s:= -1) (by norm_num)
      (P:=fun x => P (-x)) (fun j => (angularPolynomial_analytic ts j 0).comp_of_eq analyticAt_id.neg (by simp))
      (Eventually.of_forall (fun x => hN (-x))) negP (fun z hc => by simp [cr,hc])
    have verP := vertical_sign hu (s:=1) (by norm_num)
    have verN := vertical_sign hu (s:= -1) (by norm_num)
    filter_upwards [inf,pos.filter_mono nhdsWithin_le_nhds,neg.filter_mono nhdsWithin_le_nhds,
      verP.filter_mono nhdsWithin_le_nhds,verN.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with z hrad p n vp vn (nz : z≠0)
    intro crit
    have rad := hrad crit
    rcases lt_trichotomy 0 z.re with h|h|h
    · exact p (by simpa using h) crit rad
    · have imN : z.im≠0 := fun eq => nz (Complex.ext h.symm eq)
      rcases lt_or_gt_of_ne imN with hi|hi
      · exact vn h.symm (by simpa using hi) crit rad
      · exact vp h.symm (by simpa using hi) crit rad
    · exact n (by simpa using h) crit rad

end MixedLoewner.Analytic.Gradient
