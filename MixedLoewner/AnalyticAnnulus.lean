import MixedLoewner.AnalyticZeroFactor
import MixedLoewner.Homotopy

/-! # The argument principle for analytic functions on an annulus

The winding difference counts the actual analytic zeros with their orders.
Remove their finite linear factors and deform the two boundary circles
through the nonvanishing remaining function. -/

noncomputable section
open Complex Set Filter Metric
open scoped Topology BigOperators
namespace MixedLoewner.Analytic

def closedAnnulus (r R : ℝ) : Set ℂ := {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}

private theorem compact_annulus (r R : ℝ) : IsCompact (closedAnnulus r R) := by
  have h : closedAnnulus r R = closedBall (0:ℂ) R \ ball 0 r := by ext z; simp [closedAnnulus,and_comm]
  rw [h]
  exact (isCompact_closedBall _ _).diff isOpen_ball

private theorem normalDirection {z : ℂ} (hz : 0 < ‖z‖) :
    ∃ v : ℂ, ‖v‖=1 ∧ (‖z‖:ℂ)*v=z := by
  have hn : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hz.ne'
  refine ⟨z/‖z‖, ?_, ?_⟩
  · rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hz,div_self hz.ne']
  · field_simp

private theorem order_finite_on_annulus {f : ℂ → ℂ} {r R : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedAnnulus r R))
    (hfree : ∀ z : ℂ, ‖z‖ = R → f z ≠ 0) (z : ℂ) (hz : z ∈ closedAnnulus r R) :
    (hf z hz).order ≠ ⊤ := by
  obtain ⟨v,hv,hvz⟩ := normalDirection (hr.trans_le hz.1)
  let φ (x : ℝ) := (x:ℂ)*v
  let U := φ '' Icc r R
  have hsub : U ⊆ closedAnnulus r R := by
    rintro _ ⟨x,hx,rfl⟩
    simpa [closedAnnulus, φ, norm_mul, hv, abs_of_pos (hr.trans_le hx.1)] using hx
  have hpc : IsPreconnected U := isPreconnected_Icc.image φ
    (Complex.continuous_ofReal.mul continuous_const).continuousOn
  have hR : 0 < R := hr.trans_le (hz.1.trans hz.2)
  have hRmem : φ R ∈ U := ⟨R,⟨hz.1.trans hz.2, le_rfl⟩,rfl⟩
  have hzmem : z ∈ U := ⟨‖z‖,hz,hvz⟩
  apply (hf.mono hsub).order_ne_top_of_isPreconnected hpc hRmem hzmem
  rw [((hf.mono hsub) _ hRmem).order_eq_zero_iff.mpr (hfree _ (by
    simp [φ,norm_mul,hv,abs_of_pos hR]))]
  simp

private theorem circle_scale {f : ℂ → ℂ} (s : ℝ) (k : ℤ) :
    circleWinding (fun z => f ((s:ℂ)*z)) 1 k ↔ circleWinding f s k := by
  simp only [circleWinding, circleMap_zero, Complex.ofReal_one, one_mul]

/-- The inner radius may be zero, in which case the inner loop is constant. -/
theorem circleWinding_iff_on_zeroFree_annulus {g : ℂ → ℂ} {r R : ℝ}
    (hr : 0 ≤ r) (hrs : r ≤ R) (hg : ContinuousOn g (closedAnnulus r R))
    (hn : ∀ z ∈ closedAnnulus r R, g z ≠ 0) (k : ℤ) :
    circleWinding g r k ↔ circleWinding g R k := by
  let radius (s : ℝ) := r + s*(R-r)
  let φ (x : ℝ × ℂ) := ((radius x.1 : ℝ):ℂ)*x.2
  let H (s : ℝ) (z : ℂ) := g (φ (s,z))
  have hm : MapsTo φ (Icc (0:ℝ) 1 ×ˢ sphere (0:ℂ) 1) (closedAnnulus r R) := by
    intro x hx
    have h1 : 0 ≤ radius x.1 - r := by dsimp [radius]; nlinarith [mul_nonneg hx.1.1 (sub_nonneg.mpr hrs)]
    have h2 : radius x.1 ≤ R := by dsimp [radius]; nlinarith [mul_nonneg (sub_nonneg.mpr hx.1.2) (sub_nonneg.mpr hrs)]
    have hnorm : ‖x.2‖=1 := by simpa using hx.2
    change r ≤ ‖((radius x.1 : ℝ):ℂ)*x.2‖ ∧ ‖((radius x.1 : ℝ):ℂ)*x.2‖ ≤ R
    simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ radius x.1 by linarith),
      hnorm,mul_one]
    exact ⟨by linarith,h2⟩
  have hφ : Continuous φ := by unfold φ radius; fun_prop
  have hom := circleWinding_iff_of_homotopy (H := H) zero_lt_one
    (hg.comp hφ.continuousOn hm) (fun s hs z hz => hn _ (hm ⟨hs,hz⟩)) k
  have hstart : H 0 = fun z => g ((r:ℂ)*z) := by funext z; simp [H,φ,radius]
  have hend : H 1 = fun z => g ((R:ℂ)*z) := by funext z; simp [H,φ,radius]
  rwa [hstart,hend,circle_scale,circle_scale] at hom

theorem pow_circle_winding {f : ℂ → ℂ} {s : ℝ} (hs : 0 < s) {k : ℤ}
    (h : circleWinding f s k) (n : ℕ) :
    circleWinding (fun z => (f z)^n) s ((n:ℤ)*k) := by
  induction n with
  | zero => simpa using circleWinding_const hs 1 one_ne_zero
  | succ n ih => simpa [pow_succ,add_mul] using circleWinding_mul ih h

theorem divisor_circle_winding (T : Finset ℂ) (n : ℂ → ℕ)
    {s : ℝ} (hs : 0 < s) (hn : ∀ a ∈ T, ‖a‖ ≠ s) :
    circleWinding (fun z => ∏ a ∈ T, (z-a)^(n a)) s
      (∑ a ∈ T, if ‖a‖<s then (n a:ℤ) else 0) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using circleWinding_const hs 1 one_ne_zero
  | @insert a T ha ih =>
    have h1 := pow_circle_winding hs (linear_circle_winding hs a (hn a (by simp))) (n a)
    have h2 := ih (fun b hb => hn b (Finset.mem_insert_of_mem hb))
    by_cases h : ‖a‖<s <;> simpa [h,ha] using circleWinding_mul h1 h2

/-- The annular counting identity, with genuine analytic zero multiplicities. -/
theorem analytic_annulus_winding {f : ℂ → ℂ} {r R : ℝ} {kR kr : ℤ}
    (hr : 0 < r) (hrs : r < R) (hf : AnalyticOnNhd ℂ f (closedAnnulus r R))
    (hfr : ∀ z : ℂ, ‖z‖=r → f z≠0) (hfR : ∀ z : ℂ, ‖z‖=R → f z≠0)
    (wr : circleWinding f r kr) (wR : circleWinding f R kR) :
    ∃ Z : Finset ℂ, (∀ z, z ∈ Z ↔ r < ‖z‖ ∧ ‖z‖ < R ∧ f z = 0) ∧
      kR-kr = ∑ z ∈ Z, (analyticMultiplicity f z : ℤ) := by
  obtain ⟨Z,g,hZ,hg,hgn,he⟩ := factor_analytic_zeros (compact_annulus r R) hf
    (order_finite_on_annulus hr hf hfR)
  have hZ' (z : ℂ) : z ∈ Z ↔ r < ‖z‖ ∧ ‖z‖ < R ∧ f z = 0 := by
    rw [hZ]
    constructor
    · rintro ⟨⟨ha,hb⟩,hz⟩
      exact ⟨ha.lt_of_ne (fun hh => hfr _ hh.symm hz), hb.lt_of_ne (fun hh => hfR _ hh hz),hz⟩
    · rintro ⟨ha,hb,hz⟩; exact ⟨⟨ha.le,hb.le⟩,hz⟩
  have hcirc {s : ℝ} (hs : 0 < s) (hsr : r ≤ s) (hsR : s ≤ R) (t : ℝ) :
      circleMap 0 s t ∈ closedAnnulus r R := by
    simpa [closedAnnulus,abs_of_pos hs] using And.intro hsr hsR
  have hir := hcirc hr le_rfl hrs.le
  have hor := hcirc (hr.trans hrs) hrs.le le_rfl
  have hmap : Continuous (circleMap (0:ℂ) r) := by unfold circleMap; fun_prop
  obtain ⟨K,wg⟩ := exists_circleWinding (hg.comp_continuous hmap hir).continuousOn
    (fun t _ => hgn _ (hir t))
  have wgR := (circleWinding_iff_on_zeroFree_annulus hr.le hrs.le hg hgn K).mp wg
  have hdivr := divisor_circle_winding Z (analyticMultiplicity f) hr
    (fun a ha => ((hZ' a).mp ha).1.ne')
  have hdivR := divisor_circle_winding Z (analyticMultiplicity f) (hr.trans hrs)
    (fun a ha => ((hZ' a).mp ha).2.1.ne)
  have hsumr : (∑ a ∈ Z, if ‖a‖<r then (analyticMultiplicity f a:ℤ) else 0)=0 :=
    Finset.sum_eq_zero (fun a ha => if_neg (not_lt_of_gt ((hZ' a).mp ha).1))
  have hsumR : (∑ a ∈ Z, if ‖a‖<R then (analyticMultiplicity f a:ℤ) else 0) =
      ∑ a ∈ Z, (analyticMultiplicity f a:ℤ) :=
    Finset.sum_congr rfl (fun a ha => if_pos ((hZ' a).mp ha).2.1)
  rw [hsumr] at hdivr
  rw [hsumR] at hdivR
  have hi := circleWinding_unique wr ((circleWinding_congr_on (fun t => (he _ (hir t)).symm)).mp
    (circleWinding_mul hdivr wg))
  have ho := circleWinding_unique wR ((circleWinding_congr_on (fun t => (he _ (hor t)).symm)).mp
    (circleWinding_mul hdivR wgR))
  exact ⟨Z,hZ',by omega⟩

end MixedLoewner.Analytic
