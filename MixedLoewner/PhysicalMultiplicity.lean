import MixedLoewner.GeometricRay
import MixedLoewner.SheetDepth
import MixedLoewner.RepeatedSheets
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # An isolated mixed zero bounds the multiplicity of every real Puiseux germ -/
noncomputable section
open Complex Polynomial Filter Finset Classical
open scoped Topology
namespace MixedLoewner.PuiseuxSheets

theorem PreparedGerm.extract_sheet {F : ℂ × ℂ → ℂ} (P : PreparedGerm F) (i : Fin P.system.sheets.length) :
    let a := P.system.sheets.get i
    let m := (P.system.identicalSheets i).card
    ∃ V : ℂ × ℂ → ℂ, AnalyticAt ℂ V (0,0) ∧
      ∀ᶠ z : ℂ × ℂ in 𝓝 (0,0), F (z.1^P.e,z.2) = (z.2-a z.1)^m * V z := by
  let S := P.system
  let I := S.identicalSheets i
  let a := S.sheets.get i
  let V (z : ℂ × ℂ) := P.unit z * ∏ j ∈ Iᶜ, (z.2-S.sheets.get j z.1)
  have ha (j : Fin S.sheets.length) : AnalyticAt ℂ (S.sheets.get j) 0 := (S.convergent j).analyticAt
  have hj (j : Fin S.sheets.length) : AnalyticAt ℂ (fun z : ℂ × ℂ => z.2-S.sheets.get j z.1) (0,0) :=
    analyticAt_snd.sub ((ha j).comp_of_eq analyticAt_fst rfl)
  refine ⟨V,P.analyticUnit.mul ((Iᶜ).analyticAt_prod (fun j _ => hj j)),?_⟩
  have hsame : ∀ᶠ t : ℂ in 𝓝 0, ∀ j ∈ I, S.sheets.get j t = a t := by
    apply (eventually_all.mpr fun j : Fin S.sheets.length => ?_)
    by_cases hj : j ∈ I
    · apply ((S.coefficients_eq_iff_germ j i).mp (mem_filter.mp hj).2).mono
      exact fun t hh _ => hh
    · exact Eventually.of_forall fun _ hh => (hj hh).elim
  have he : ∀ᶠ z : ℂ × ℂ in 𝓝 (0,0), ∀ j ∈ I, S.sheets.get j z.1 = a z.1 :=
    (show Tendsto (Prod.fst : ℂ × ℂ → ℂ) (𝓝 (0,0)) (𝓝 0) from
      (continuous_fst.continuousAt (x := ((0,0) : ℂ × ℂ))).tendsto).eventually hsame
  filter_upwards [P.factorization,he] with z hz hs
  have hprod : (P.roots.map (fun h => z.2-h z.1)).prod = ∏ j : Fin S.sheets.length, (z.2-S.sheets.get j z.1) := by
    change (P.roots.map _).prod = ∏ j : Fin P.roots.length, (z.2-P.roots.get j z.1)
    conv_lhs => rw [← List.ofFn_get P.roots,List.map_ofFn,List.prod_ofFn]
    rfl
  have hident : ∏ j ∈ I, (z.2-S.sheets.get j z.1) = (z.2-a z.1)^I.card := by
    rw [Finset.prod_congr rfl (fun j hj => congrArg (fun v => z.2-v) (hs j hj))]
    simp
  rw [hz,hprod,← I.prod_mul_prod_compl,hident]
  change P.unit z * (_ * _) = _ * (P.unit z * _)
  ring

private def inversePower (e : ℕ) (x : ℝ) := Real.exp (Real.log x*(e:ℝ)⁻¹)

private theorem inversePower_eq (e : ℕ) {x : ℝ} (hx : 0 < x) :
    inversePower e x = x^((e:ℝ)⁻¹) := (Real.rpow_def_of_pos hx _).symm

private theorem inversePower_analytic (e : ℕ) {x : ℝ} (hx : 0 < x) :
    AnalyticAt ℝ (inversePower e) x := analyticAt_rexp.comp ((analyticAt_log hx).mul analyticAt_const)

/-- Isolation for the physical unramified mixed operator rules out a high
multiplicity real sheet off the central fiber. The inverse power coordinate
is used only at strictly positive x, where it is analytic. -/
theorem PreparedGerm.real_multiplicity_le {F : ℂ × ℂ → ℂ} (P : PreparedGerm F)
    (bs : List ℂ) {f : ℂ → ℂ}
    (hext : f =ᶠ[𝓝 0] fun z => F ((z.re:ℂ),(z.im:ℂ)))
    (hiso : Analytic.IsolatedZero (Analytic.mixed bs f))
    (i : Fin P.system.sheets.length) (hi : P.system.realSheet i) :
    (P.system.identicalSheets i).card ≤ bs.length := by
  by_contra! hlarge
  let a := P.system.sheets.get i
  let m := (P.system.identicalSheets i).card
  obtain ⟨V,hV,hfac⟩ := P.extract_sheet i
  have ha : AnalyticAt ℂ a 0 := (P.system.convergent i).analyticAt
  have ha0 : a 0 = 0 := P.through_origin _ (List.get_mem P.roots i)
  let pt (t : ℝ) : ℂ := ⟨t^P.e,(a (t:ℂ)).re⟩
  let zt (t : ℝ) : ℂ × ℂ := ((t:ℂ),a (t:ℂ))
  have tlim : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have alim : Tendsto (fun t : ℝ => a (t:ℂ)) (𝓝[>] 0) (𝓝 0) := ha0 ▸ ha.continuousAt.tendsto.comp tlim
  have zlim : Tendsto zt (𝓝[>] 0) (𝓝 (0,0)) := tlim.prodMk_nhds alim
  have plim : Tendsto pt (𝓝[>] 0) (𝓝 0) := by
    have he (t : ℝ) : pt t = (t:ℂ)^P.e + ((a (t:ℂ)).re:ℂ)*Complex.I := by
      apply Complex.ext <;> simp [pt,← ofReal_pow]
    simp only [funext he]
    have hR := continuous_ofReal.continuousAt.tendsto.comp (continuous_re.continuousAt.tendsto.comp alim)
    simpa [zero_pow P.positive.ne'] using (tlim.pow P.e).add (hR.mul_const Complex.I)
  obtain ⟨_,r,hr,hn⟩ := hiso
  have hrad := plim.eventually (Metric.ball_mem_nhds (0:ℂ) hr)
  have facnear := zlim.eventually (eventually_eventually_nhds.mpr hfac)
  have extnear := plim.eventually (eventually_eventually_nhds.mpr hext)
  have no : ∀ᶠ _ : ℝ in 𝓝[>] 0, False := by
    filter_upwards [self_mem_nhdsWithin,hi,tlim.eventually ha.eventually_analyticAt,
      zlim.eventually hV.eventually_analyticAt,facnear,extnear,hrad] with t hpos him hAt hAV hEq hPhys hradius
    have ht : 0 < t := hpos
    have hx : 0 < (pt t).re := pow_pos ht _
    have hinv : inversePower P.e (pt t).re = t := (inversePower_eq _ hx).trans
      (Real.pow_rpow_inv_natCast ht.le P.positive.ne')
    have haReal : (((a (t:ℂ)).re : ℝ) : ℂ) = a (t:ℂ) := conj_eq_iff_re.mp (conj_eq_iff_im.mpr him)
    let s (w : ℂ) := ((inversePower P.e w.re : ℝ) : ℂ)
    let Z (w : ℂ) : ℂ × ℂ := (s w,(w.im:ℂ))
    have hs : AnalyticAt ℝ s (pt t) := (ofRealCLM.analyticAt _).comp ((inversePower_analytic _ hx).comp (reCLM.analyticAt _))
    have hs0 : s (pt t) = (t:ℂ) := congrArg Complex.ofReal hinv
    have hZ : AnalyticAt ℝ Z (pt t) := hs.prod ((ofRealCLM.analyticAt _).comp (imCLM.analyticAt _))
    have hZ0 : Z (pt t) = zt t := Prod.ext hs0 haReal
    have hE := (hZ0 ▸ hZ.continuousAt.tendsto).eventually hEq
    let phi (w : ℂ) := (w.im:ℂ)-a (s w)
    have hphi : AnalyticAt ℝ phi (pt t) :=
      ((ofRealCLM.analyticAt _).comp (imCLM.analyticAt _)).sub
        ((hAt.restrictScalars (𝕜 := ℝ)).comp_of_eq hs hs0)
    have hz : phi (pt t) = 0 := by
      change ((a (t:ℂ)).re:ℂ)-a (s (pt t)) = 0
      simp [hs0,haReal]
    have hposx : ∀ᶠ w : ℂ in 𝓝 (pt t), 0 < w.re := continuous_re.continuousAt.eventually_const_lt hx
    have hfactor : f =ᶠ[𝓝 (pt t)] fun w => (phi w)^m*V (Z w) := by
      filter_upwards [hPhys,hE,hposx] with w h1 h2 h3
      have hx' : (s w)^P.e = (w.re:ℂ) := by
        change ((inversePower P.e w.re:ℂ))^P.e = _
        rw [← ofReal_pow,inversePower_eq _ h3,Real.rpow_inv_natCast_pow h3.le P.positive.ne']
      change F ((s w)^P.e,(w.im:ℂ)) = (phi w)^m*V (Z w) at h2
      rw [hx'] at h2
      exact h1.trans h2
    have hzero := Analytic.mixed_zero_of_repeated_sheet bs hlarge hphi
      ((hAV.restrictScalars (𝕜 := ℝ)).comp_of_eq hZ hZ0) hz hfactor
    have hpt : pt t ≠ 0 := by
      intro h
      exact hx.ne' (by simp [h])
    exact hn (pt t) (norm_pos_iff.mpr hpt) (by simpa using hradius) hzero
  exact no.exists.choose_spec

/-- For an isolated physical mixed zero, finite resolution follows from
the convergent sheets. The sole analytic packet hypothesis remaining is
the terminal sign comparison on the actual chart polynomials. -/
theorem isolated_geometric_packet_bound (A : GermPair) (x : A.Node)
    (bs : List ℂ) (horder : bs.length = A.cs.length)
    (hi : Analytic.IsolatedZero (Analytic.mixed bs (Analytic.asComplex (realInput A.input))))
    (w : Fin A.Q.system.sheets.length → ℤ) (c : ChartAssembly.Comparisons)
    (terms : ∀ y : A.Node, PolynomialSites.FaceTerminals c y.g A.cs.length (y.charge w)) :
    x.outputSum w ≤ (A.cs.length:ℤ) - x.inputCount := by
  have hext : Analytic.asComplex (realInput A.input) =ᶠ[𝓝 0]
      fun z => A.input ((z.re:ℂ),(z.im:ℂ)) := by
    have hcont : Tendsto (fun z : ℂ => (z.re,z.im)) (𝓝 0) (𝓝 (0,0)) :=
      continuous_re.continuousAt.tendsto.prodMk_nhds continuous_im.continuousAt.tendsto
    filter_upwards [hcont.eventually A.realInputGerm] with z hz
    exact conj_eq_iff_re.mp (conj_eq_iff_im.mpr hz)
  obtain ⟨N,hN⟩ := A.P.system.depth_bound_of_real_multiplicity A.cs.length
    (fun i h => horder ▸ A.P.real_multiplicity_le bs hext hi i h)
  exact geometric_packet_bound A x w c terms ⟨N,fun y => hN y.b y.p y.mass⟩

end MixedLoewner.PuiseuxSheets
