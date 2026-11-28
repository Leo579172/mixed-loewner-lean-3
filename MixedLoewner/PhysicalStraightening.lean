import MixedLoewner.MatchedSlope

/-! # Straightening the physical radius using only original field values

The homotopy below is a real radial interpolation between the small circle
and the line x=ρ in the frame of the unit tangent u. Isolation gives
nonvanishing over the entire compact band. At the two diameter endpoints
the real projection stays nonzero, by applying the angular chart estimate
at each intermediate positive physical radius.
-/
noncomputable section
open Complex Set Metric Filter MixedLoewner.Crossings
open scoped BigOperators Topology
namespace MixedLoewner.Analytic

def radialStretch (s t : ℝ) : ℝ := 1+s*(Real.sqrt (1+t^2)-1)

theorem radialStretch_range {r s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc (-r) r) :
    1 ≤ radialStretch s t ∧ radialStretch s t ≤ 1+r := by
  have hnorm := abs_le.mpr ht
  have hrr := (abs_nonneg t).trans hnorm
  have h1 : 1 ≤ Real.sqrt (1+t^2) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 1+t^2 by positivity),Real.sqrt_nonneg (1+t^2),sq_nonneg t]
  have h2 : Real.sqrt (1+t^2) ≤ 1+r := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith [sq_le_sq₀ (abs_nonneg t) hrr |>.mpr hnorm, sq_abs t]⟩
  unfold radialStretch
  constructor
  · linarith [mul_nonneg hs.1 (sub_nonneg.mpr h1)]
  · linarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr h1)]

def physicalChart (f : ℂ → ℂ) (e : ℕ) (c u : ℂ) (ρ t : ℝ) : ℂ :=
  f ((ρ:ℂ)*slopeDirection u t)/(ρ:ℂ)^e/c

def straightChart (f : ℂ → ℂ) (e : ℕ) (c u : ℂ) (ρ t : ℝ) : ℂ :=
  f ((ρ:ℂ)*u*(1+(t:ℂ)*I))/(ρ:ℂ)^e/c

def stretchChart (f : ℂ → ℂ) (e : ℕ) (c u : ℂ) (ρ s t : ℝ) : ℂ :=
  f (((ρ*radialStretch s t : ℝ):ℂ)*slopeDirection u t)/(ρ:ℂ)^e/c

theorem stretchChart_zero (f : ℂ → ℂ) (e : ℕ) (c u : ℂ) (ρ : ℝ) :
    stretchChart f e c u ρ 0 = physicalChart f e c u ρ := by
  funext t
  simp [stretchChart,radialStretch,physicalChart]

theorem stretchChart_one (f : ℂ → ℂ) (e : ℕ) (c u : ℂ) (ρ : ℝ) :
    stretchChart f e c u ρ 1 = straightChart f e c u ρ := by
  funext t
  have hn : (Real.sqrt (1+t^2) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [stretchChart,straightChart,radialStretch,one_mul,add_sub_cancel,add_sub_cancel_left,
    slopeDirection_cartesian]
  congr 3
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hn]
  ring

theorem stretchChart_at_radius (f : ℂ → ℂ) (e : ℕ) (c u : ℂ) (ρ s t : ℝ) (hρ : ρ ≠ 0)
    (ha : radialStretch s t ≠ 0) :
    stretchChart f e c u ρ s t = ((radialStretch s t:ℝ):ℂ)^e *
      physicalChart f e c u (ρ*radialStretch s t) t := by
  simp only [stretchChart,physicalChart,Complex.ofReal_mul,mul_pow]
  have ha' : ((radialStretch s t:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hρ' : (ρ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  by_cases hc : c=0
  · simp [hc]
  · field_simp
    ring

private theorem slope_real_cont (u : ℂ) : Continuous (fun t : ℝ => slopeDirection u t) := by
  change Continuous (fun t : ℝ => u * anglePoint (Complex.arctan t))
  simp_rw [←Complex.ofReal_arctan]
  apply continuous_const.mul
  exact (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).comp
    Real.continuous_arctan

/-- The analytic geometric inputs of the real homotopy, for any packet with
controlled physical endpoints at all sufficiently small radii. -/
theorem stretchChart_band {f : ℂ → ℂ} (hf : AnalyticAt ℝ f 0) (hi : IsolatedZero f)
    (e : ℕ) {c u : ℂ} (hc : c ≠ 0) (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r)
    (hends : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| = r → (physicalChart f e c u ρ t).re ≠ 0) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      let H := stretchChart f e c u ρ
      ContinuousOn (Function.uncurry H) (Icc 0 1 ×ˢ Icc (-r) r) ∧
      (∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (-r) r, H s t ≠ 0) ∧
      (∀ s ∈ Icc (0:ℝ) 1, (H s (-r)).re ≠ 0 ∧ (H s r).re ≠ 0) ∧
      AnalyticOnNhd ℝ (straightChart f e c u ρ) (Icc (-r) r) := by
  obtain ⟨a,ha,hend⟩ := Metric.mem_nhdsWithin_iff.mp hends
  obtain ⟨b,hb,hA⟩ := Metric.eventually_nhds_iff.mp hf.eventually_analyticAt
  obtain ⟨_,d,hd,hzero⟩ := hi
  let R := min a (min b d) / (1+r)
  have hR : 0 < R := div_pos (lt_min ha (lt_min hb hd)) (by linarith)
  have hpos : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  filter_upwards [hpos,(eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds] with ρ hρ hsmall
  let H := stretchChart f e c u ρ
  let ξ (s t : ℝ) : ℂ := ((ρ*radialStretch s t : ℝ):ℂ)*slopeDirection u t
  have hdata (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : t ∈ Icc (-r) r) :
      0 < ρ*radialStretch s t ∧ ‖ξ s t‖ = ρ*radialStretch s t ∧ ρ*radialStretch s t < min a (min b d) := by
    obtain ⟨h1,h2⟩ := radialStretch_range hs ht
    have hpos' := mul_pos hρ (zero_lt_one.trans_le h1)
    exact ⟨hpos',by simp [ξ,norm_mul,slopeDirection_on_real hu,abs_of_pos hρ,abs_of_pos (zero_lt_one.trans_le h1)],
      (mul_le_mul_of_nonneg_left h2 hρ.le).trans_lt ((lt_div_iff₀ (by linarith : 0<1+r)).mp hsmall)⟩
  have hac (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : t ∈ Icc (-r) r) : AnalyticAt ℝ f (ξ s t) := by
    obtain ⟨_,he,hsz⟩ := hdata s hs t ht
    exact hA (y := ξ s t) (by rw [dist_zero_right,he]; exact (lt_min_iff.mp (lt_min_iff.mp hsz).2).1)
  have hξ : Continuous (Function.uncurry ξ) := by
    change Continuous (fun x : ℝ × ℝ => ((ρ*radialStretch x.1 x.2 : ℝ):ℂ)*slopeDirection u x.2)
    apply Continuous.mul _ ((slope_real_cont u).comp continuous_snd)
    apply Complex.continuous_ofReal.comp
    unfold radialStretch
    fun_prop
  refine ⟨?_,?_,?_,?_⟩
  · apply ContinuousOn.div_const (ContinuousOn.div_const _ _) _
    intro x hx
    have hc0 : ContinuousAt f (Function.uncurry ξ x) := (hac x.1 hx.1 x.2 hx.2).continuousAt
    exact (hc0.comp hξ.continuousAt).continuousWithinAt
  · intro s hs t ht
    obtain ⟨hpos',he,hsz⟩ := hdata s hs t ht
    have hz : f (ξ s t) ≠ 0 := hzero _ (by rwa [he]) (by rw [he]; exact (lt_min_iff.mp (lt_min_iff.mp hsz).2).2)
    exact div_ne_zero (div_ne_zero hz (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hρ.ne'))) hc
  · intro s hs
    have hboth (x : ℝ) (hx : |x|=r) : (H s x).re ≠ 0 := by
      have hxr := (abs_le.mp hx.le)
      obtain ⟨hpos',_,hsz⟩ := hdata s hs x hxr
      have hα := (radialStretch_range hs hxr).1
      have hget := hend (a := ρ*radialStretch s x) ⟨by simpa [abs_of_pos hρ,abs_of_pos (zero_lt_one.trans_le hα)] using (lt_min_iff.mp hsz).1,hpos'⟩ x hx
      change (stretchChart f e c u ρ s x).re ≠ 0
      rw [stretchChart_at_radius _ _ _ _ _ _ _ hρ.ne' (zero_lt_one.trans_le hα).ne',
        ←Complex.ofReal_pow,Complex.re_ofReal_mul]
      exact mul_ne_zero (pow_ne_zero _ (zero_lt_one.trans_le hα).ne') hget
    exact ⟨hboth _ (by simp [abs_of_pos hr]),hboth _ (abs_of_pos hr)⟩
  · intro t ht
    have he : ξ 1 t = (ρ:ℂ)*u*(1+(t:ℂ)*I) := by
      have hn : Real.sqrt (1+t^2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      unfold ξ radialStretch
      rw [slopeDirection_cartesian]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hn]
      ring
    have hand := hac 1 ⟨zero_le_one,le_rfl⟩ t ht
    rw [he] at hand
    have hg : AnalyticAt ℝ (fun t : ℝ => (ρ:ℂ)*u*(1+(t:ℂ)*I)) t :=
      analyticAt_const.mul (analyticAt_const.add ((Complex.ofRealCLM.analyticAt _).mul analyticAt_const))
    exact ((hand.comp_of_eq hg rfl).div analyticAt_const (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hρ.ne'))).div
      analyticAt_const hc

end MixedLoewner.Analytic
