import MixedLoewner.RawFit

/-! # First shear from the fitted input

The normalized complementary component extends jointly across the radial
divisor after the exact moving-center correction is applied. Its boundary
is the explicit angular polynomial expression in the projected profile and
its primitive. -/

noncomputable section
open Complex Filter Set
open scoped Topology BigOperators
namespace MixedLoewner.Characteristic

private theorem shear_on_chart {F : ℂ → ℝ} {G : ℝ × ℝ → ℝ} {B b' : ℝ → ℝ}
    {e s h : ℕ} (he : 0 < e) (hes : e < s) {t v : ℝ} (ht : 0 < t)
    (hF : DifferentiableAt ℝ F (polyChart B e s (t,v))) (hG : DifferentiableAt ℝ G (t,v))
    (hB : HasDerivAt B ((e:ℝ)*t^(e-1)*b' t) t)
    (hval : (fun z => F (polyChart B e s z)) =ᶠ[𝓝 (t,v)] fun z => z.1^(h+s)*G z) :
    (fderiv ℝ F (polyChart B e s (t,v))) (shearDirection (b' t)) =
    t^(h+(s-e)) * (((h+s:ℕ):ℝ)*G (t,v)+t*radial G (t,v)-s*v*angular G (t,v))/(e:ℝ) := by
  let D := fderiv ℝ F (polyChart B e s (t,v))
  have hT := transverse_step he hes ht hF hG hB hval 0
  have hX := transverse_step he hes ht hF hG hB hval 1
  have hz : transDirection 0 = I := by simp [transDirection]
  have ho : transDirection 1 = -(1:ℂ)+I := by simp [transDirection]
  rw [hz] at hT
  rw [ho] at hX
  change D _ = _ at hT hX ⊢
  simp only [map_add,map_neg,nextProfile,one_mul,zero_mul,add_zero,zero_div,sub_zero] at hT hX
  simp only [shearDirection,map_add,map_smul,smul_eq_mul,pow_add]
  linear_combination -hX + (1+b' t)*hT

/-- Joint analytic profile of the shear-corrected complementary field,
including the first boundary coefficient and its canonically normalized
primitive. The shearing coefficients are allowed to vary with the center. -/
theorem raw_first_shear {d e s h : ℕ} (hd : 0 < d) (he : 0 < e) (hes : e < s)
    (c w : Fin d → ℝ) (hw : ∑ i, w i=1)
    {B b' : ℝ → ℝ} (hb : AnalyticAt ℝ b' 0) (h0 : b' 0 = 0)
    (hB : ∀ᶠ t in 𝓝 0, HasDerivAt B ((e:ℝ)*t^(e-1)*b' t) t)
    {F : ℂ → ℝ} {A P : ℝ × ℝ → ℝ} (hA : AnalyticAt ℝ A (0,0)) (hP : AnalyticAt ℝ P (0,0))
    (hF : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), 0 < z.1 → AnalyticAt ℝ F (polyChart B e s z))
    (hraw : Carries B e s 0 0 F A) (hprojected : Carries B e s h 0 (characteristicH c F) P)
    (hPn : ¬ (∀ᶠ a in 𝓝 0, P (0,a)=0))
    (traces : ∀ j < d, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j F (polyChart B e s (t,0)) = 0) :
    ∃ (S : ℝ × ℝ → ℝ) (J : ℝ → ℝ), AnalyticAt ℝ S (0,0) ∧
      AnalyticAt ℝ J 0 ∧ J 0=0 ∧ deriv J =ᶠ[𝓝 0] (fun a => P (0,a)) ∧
      (∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), 0<z.1 →
        characteristicY c w F (polyChart B e s z) +
          b' z.1*characteristicH c F (polyChart B e s z)*(∑ i, w i/(1+c i*b' z.1)) =
        z.1^(h+(s-e))*S z) ∧
      (∀ᶠ a in 𝓝 0, S (0,a) = (((h+s:ℕ):ℝ)*J a - (s:ℝ)*a*P (0,a))/(e:ℝ)) := by
  obtain ⟨g,J,hJ,hJ0,hJP,hg⟩ := raw_fit_common_primitive hd he hes c hb h0 hB hA hP hF hraw hprojected hPn traces
  let D (i : Fin d) (z : ℝ × ℝ) := 1+c i*b' z.1
  let S (z : ℝ × ℝ) := ∑ i, (w i/D i z) *
    ((((h+s:ℕ):ℝ)*g i z + z.1*radial (g i) z - s*z.2*angular (g i) z)/(e:ℝ))
  have hbq : AnalyticAt ℝ (fun z : ℝ × ℝ => b' z.1) (0,0) := hb.comp_of_eq analyticAt_fst rfl
  have hden (i : Fin d) : AnalyticAt ℝ (D i) (0,0) := analyticAt_const.add (analyticAt_const.mul hbq)
  have hden0 (i : Fin d) : D i (0,0)≠0 := by simp [D,h0]
  have hS : AnalyticAt ℝ S (0,0) := by
    apply Finset.analyticAt_sum
    intro i _
    have hg' := (hg i).1
    have hd' (u : ℝ × ℝ) : AnalyticAt ℝ (fun z => fderiv ℝ (g i) z u) (0,0) :=
      ((ContinuousLinearMap.apply ℝ ℝ u).analyticAt _).comp hg'.fderiv
    have heq : (e:ℝ) ≠ 0 := by exact_mod_cast he.ne'
    exact (analyticAt_const.div (hden i) (hden0 i)).mul
      ((((analyticAt_const.mul hg').add (analyticAt_fst.mul (hd' (1,0)))).sub
        ((analyticAt_const.mul analyticAt_snd).mul (hd' (0,1)))).div analyticAt_const heq)
  refine ⟨S,J,hS,hJ,hJ0,hJP,?_,?_⟩
  · have hopen := eventually_all.mpr (fun i => (hden i).continuousAt.tendsto.eventually_ne (hden0 i))
    have hnear := eventually_all.mpr (fun i => (hg i).1.eventually_analyticAt)
    have hval := eventually_all.mpr (fun i => eventually_eventually_nhds.mpr (hg i).2.1)
    have hBn : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), HasDerivAt B ((e:ℝ)*z.1^(e-1)*b' z.1) z.1 :=
      (show Tendsto Prod.fst (𝓝 ((0,0) : ℝ × ℝ)) (𝓝 0) from continuous_fst.continuousAt.tendsto).eventually hB
    filter_upwards [hF,hopen,hnear,hval,hBn] with z hf hop hng hv hbn hz
    rw [characteristicY_shear c w (hf hz) _ hop]
    change _ = z.1^_*∑ i, _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hpos : ∀ᶠ y : ℝ × ℝ in 𝓝 z, 0 < y.1 :=
      continuous_fst.continuousAt.tendsto.eventually (lt_mem_nhds hz)
    have hh := ((hv i).and hpos).mono (fun y hy => hy.1 hy.2)
    rw [shear_on_chart he hes hz (cofactor_analyticAt c i (hf hz)).differentiableAt
      (hng i).differentiableAt hbn hh]
    dsimp [D]
    ring
  · have near : Tendsto (fun a : ℝ => ((0,a):ℝ × ℝ)) (𝓝 0) (𝓝 (0,0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have hgs := eventually_all.mpr (fun i => near.eventually (hg i).1.eventually_analyticAt)
    have hfib := eventually_all.mpr (fun i => eventually_eventually_nhds.mpr (hg i).2.2)
    filter_upwards [hgs,hfib,hJP] with a hga hfib hJP
    have hang (i : Fin d) : angular (g i) (0,a)=P (0,a) := by
      have hy := ((hga i).differentiableAt.hasFDerivAt.comp_hasDerivAt a
        ((hasDerivAt_const a (0:ℝ)).prodMk (hasDerivAt_id a))).deriv
      have hgerm : (fun w => g i (0,w)) =ᶠ[𝓝 a] J := hfib i
      exact hy.symm.trans (hgerm.deriv_eq.trans hJP)
    calc
      S (0,a)= ∑ i, w i*((((h+s:ℕ):ℝ)*J a-s*a*P (0,a))/(e:ℝ)) := by
        apply Finset.sum_congr rfl
        intro i _
        simp [D,h0,(hfib i).self_of_nhds,hang i]
      _ = _ := by rw [← Finset.sum_mul,hw,one_mul]

end MixedLoewner.Characteristic
