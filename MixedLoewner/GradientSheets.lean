import MixedLoewner.GradientArcSign
import MixedLoewner.FinitePuiseux

/-! Coverage of angular-critical real points by a finite list of ramified
analytic paths, allowing loss of polynomial degree on the central fiber. -/
noncomputable section
open Complex Polynomial Filter Set
open scoped Topology
namespace MixedLoewner.Analytic.Gradient

/-- Parameterized sheet coverage in either open half-plane, without a cone condition. -/
theorem halfplane_critical_sign {u : ℂ → ℝ} (hu : AnalyticAt ℝ u 0) {s : ℝ} (hs : s*s=1)
    {P : ℂ → ℂ[X]} {N : ℕ} (ha : ∀ j, AnalyticAt ℂ (fun t => (P t).coeff j) 0)
    (hd : ∀ᶠ t in 𝓝 0, (P t).natDegree ≤ N) (hn : ¬ P =ᶠ[𝓝 0] 0)
    (he : ∀ z : ℂ, fderiv ℝ u z (I*z)=0 → (P ((s*z.re:ℝ):ℂ)).eval (z.im:ℂ)=0) :
    ∀ᶠ z : ℂ in 𝓝 0, 0<s*z.re → fderiv ℝ u z (I*z)=0 → fderiv ℝ u z z≠0 →
      0 < (u z-u 0)*fderiv ℝ u z z := by
  classical
  obtain ⟨E,k,c,v,L,hE,_,hv,hv0,_,hL,hprod⟩ := FinitePuiseux.full_projective_factorization ha hd hn
  let T (z : ℂ) : ℝ := (s*z.re)^(E:ℝ)⁻¹
  have hne : (E:ℝ)⁻¹≠0 := inv_ne_zero (Nat.cast_ne_zero.mpr hE.ne')
  have ht : Tendsto T (𝓝 0) (𝓝 0) := by
    simpa [T,Real.zero_rpow hne] using
      (((Real.continuous_rpow_const (inv_nonneg.mpr (Nat.cast_nonneg E))).comp
        (continuous_const.mul Complex.continuous_re)).continuousAt (x:=(0:ℂ))).tendsto
  have co : Tendsto ((↑) : ℝ → ℂ) (𝓝 0) (𝓝 0) := by simpa using Complex.continuous_ofReal.continuousAt (x:=0).tendsto
  have ct := co.comp ht
  let eqn (h : ℂ → ℂ) (z : ℂ) := 1 - h (T z : ℂ)*((z.im:ℂ)-c)
  let result (z : ℂ) := fderiv ℝ u z (I*z)=0 → fderiv ℝ u z z≠0 →
    0 < (u z-u 0)*fderiv ℝ u z z
  have each (h : ℂ → ℂ) (hm : h ∈ L) :
      ∀ᶠ z : ℂ in 𝓝 0, 0<s*z.re → eqn h z=0 → result z := by
    let a (x : ℂ) := c+(h x)⁻¹
    by_cases hit : 1-h 0*(0-c)=0
    · have h0 : h 0 ≠ 0 := by intro h0; simp [h0] at hit
      have a0 : a 0 = 0 := by dsimp [a]; field_simp; linear_combination hit
      have aa : AnalyticAt ℂ a 0 := analyticAt_const.fun_add ((hL h hm).inv h0)
      let γ (t : ℝ) : ℂ := ((s*t^E:ℝ):ℂ)+((a (t:ℂ)).re:ℂ)*I
      have ca : AnalyticAt ℝ (fun t : ℝ => a (t:ℂ)) 0 :=
        (aa.restrictScalars (𝕜:=ℝ)).comp_of_eq (ofRealCLM.analyticAt _) (by simp)
      have cg : AnalyticAt ℝ γ 0 := ((ofRealCLM.analyticAt _).comp
        (analyticAt_const.fun_mul (analyticAt_id.pow E))).fun_add
        (((ofRealCLM.analyticAt _).comp ((reCLM.analyticAt _).comp ca)).fun_mul analyticAt_const)
      have g0 : γ 0=0 := by simp [γ,a0,zero_pow hE.ne']
      have sn : s≠0 := by intro h0; simp [h0] at hs
      have gn : ∀ᶠ t : ℝ in 𝓝[>] 0, γ t≠0 := by
        filter_upwards [self_mem_nhdsWithin] with t (hp : 0<t)
        intro e
        have : s*t^E=0 := by simpa only [γ,add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero,zero_re] using congrArg Complex.re e
        exact (mul_ne_zero sn (pow_ne_zero _ hp.ne')) this
      have arc := arc_critical_sign hu cg g0 gn
      have lar := ht.eventually (eventually_nhdsWithin_iff.mp arc)
      filter_upwards [lar,ct.eventually ((hL h hm).continuousAt.eventually_ne h0)] with z arc nz
      intro hx eq
      have hT : 0<T z := Real.rpow_pos_of_pos hx _
      have ep : (T z)^E=s*z.re := Real.rpow_inv_natCast_pow hx.le hE.ne'
      have root : (z.im:ℂ)=a (T z) := by
        change 1-h (T z:ℂ)*((z.im:ℂ)-c)=0 at eq
        change _ = c+(h (T z:ℂ))⁻¹
        change h (T z:ℂ)≠0 at nz; field_simp; linear_combination -eq
      have ez : γ (T z)=z := by
        apply Complex.ext
        · simp only [γ,add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero,ep,← mul_assoc,hs,one_mul]
        · simpa only [γ,add_im,ofReal_im,mul_im,ofReal_re,I_re,I_im,mul_one,zero_mul,add_zero,zero_add] using (congrArg Complex.re root).symm
      exact ez ▸ arc hT
    · have tend : Tendsto (eqn h) (𝓝 0) (𝓝 (1-h 0*(0-c))) :=
        tendsto_const_nhds.sub (((hL h hm).continuousAt.tendsto.comp ct).mul
          ((co.comp (by simpa using Complex.continuous_im.continuousAt (x:=(0:ℂ)).tendsto)).sub tendsto_const_nhds))
      filter_upwards [tend.eventually_ne hit] with z nz
      exact fun _ h0 => False.elim (nz h0)
  have all := (Filter.eventually_all_finset L.toFinset).mpr (fun h hh => each h (by simpa using hh))
  filter_upwards [all,ct.eventually hprod,ct.eventually (hv.continuousAt.eventually_ne hv0)] with z hfull hf hvz
  intro hx crit
  have hT : 0<T z := Real.rpow_pos_of_pos hx _
  have hcT : (T z:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have ep : (T z)^E=s*z.re := Real.rpow_inv_natCast_pow hx.le hE.ne'
  have zero := he z crit
  rw [← ep,Complex.ofReal_pow] at zero
  change P ((T z:ℂ)^E) = _ at hf
  rw [hf,eval_mul,eval_C] at zero
  have H := (mul_eq_zero.mp zero).resolve_left (mul_ne_zero (pow_ne_zero _ hcT) hvz)
  have split (K : List (ℂ → ℂ)) :
      ((K.map (fun h => 1-C (h (T z:ℂ))*(X-C c))).prod : ℂ[X]).eval (z.im:ℂ)=0 →
      ∃ h ∈ K, eqn h z=0 := by
    induction K with
    | nil => simp
    | cons b K ih =>
      simp only [List.map_cons,List.prod_cons,eval_mul,eval_sub,eval_one,eval_C,eval_X,mul_eq_zero]
      rintro (h|h)
      · exact ⟨b,List.mem_cons_self,h⟩
      · obtain ⟨h,hh,e⟩ := ih h; exact ⟨h,List.mem_cons_of_mem _ hh,e⟩
  obtain ⟨h,hh,eh⟩ := split L H
  exact hfull h (by simpa using hh) hx eh crit

end MixedLoewner.Analytic.Gradient
