import MixedLoewner.AnalyticPacketIdentity

/-! # The upper complex angle and preservation of local multiplicities

The coordinate w=exp(iθ) identifies Im θ>0 with the inward side |w|<1.
The continued physical angular field differs from G(exp(iθ)) by a nowhere
vanishing factor. Its zero orders agree with the intrinsic orders counted
in the analytic packet identity.
-/
noncomputable section
open Complex Polynomial Filter Set Metric
open scoped BigOperators Topology
namespace MixedLoewner.Analytic

def anglePoint (θ : ℂ) : ℂ := Complex.exp (θ*I)

theorem anglePoint_ne (θ : ℂ) : anglePoint θ ≠ 0 := Complex.exp_ne_zero _

theorem norm_anglePoint (θ : ℂ) : ‖anglePoint θ‖ = Real.exp (-θ.im) := by
  simp [anglePoint,Complex.norm_exp,Complex.mul_re]

theorem upper_iff_inward (θ : ℂ) : ‖anglePoint θ‖ < 1 ↔ 0 < θ.im := by
  rw [norm_anglePoint,Real.exp_lt_one_iff]
  exact neg_lt_zero

theorem anglePoint_analytic (θ : ℂ) : AnalyticAt ℂ anglePoint θ := by
  unfold anglePoint
  fun_prop

theorem anglePoint_deriv_ne (θ : ℂ) : deriv anglePoint θ ≠ 0 := by
  have h := (Complex.hasDerivAt_exp (θ*I)).comp θ ((hasDerivAt_id θ).mul_const I)
  change deriv (Complex.exp ∘ (fun z : ℂ => z*I)) θ ≠ 0
  exact (show deriv (Complex.exp ∘ (fun z : ℂ => id z*I)) θ ≠ 0 by rw [h.deriv]; simp [Complex.exp_ne_zero])

/-- For a noncritical analytic coordinate, composition preserves the vanishing order. -/
theorem multiplicity_change_of_coordinate {F h : ℂ → ℂ} {θ : ℂ}
    (hh : AnalyticAt ℂ h θ) (hd : deriv h θ ≠ 0) (hF : AnalyticAt ℂ F (h θ)) :
    analyticMultiplicity (F ∘ h) θ = analyticMultiplicity F (h θ) := by
  have hc := hF.comp hh
  rw [analyticMultiplicity_eq hc,analyticMultiplicity_eq hF]
  suffices he : hc.order = hF.order by rw [he]
  by_cases ht : hF.order = ⊤
  · rw [ht]
    exact hc.order_eq_top_iff.mpr (hh.continuousAt.eventually (hF.order_eq_top_iff.mp ht))
  obtain ⟨v,hv,hvn,hev⟩ := hF.order_ne_top_iff.mp ht
  obtain ⟨P,hP⟩ := hh
  have hs := hP.has_fpower_series_dslope_fslope.analyticAt
  let n := hF.order.toNat
  have hhfinite : (n:ℕ∞) = hF.order := ENat.coe_toNat ht
  rw [←hhfinite]
  apply hc.order_eq_nat_iff.mpr
  refine ⟨fun t => (dslope h θ t)^n * v (h t),(hs.pow n).mul (hv.comp hP.analyticAt),
    mul_ne_zero (pow_ne_zero _ (by simpa using hd)) hvn,?_⟩
  filter_upwards [hev.comp_tendsto hP.continuousAt] with t hh'
  change F (h t) = _
  change F (h t) = (h t - h θ)^n • v (h t) at hh'
  rw [hh']
  simp only [smul_eq_mul]
  have hs' : (t-θ)*dslope h θ t = h t-h θ := sub_smul_dslope h θ t
  rw [← hs',mul_pow]
  ring

/-- The unscaled analytic continuation in complex angle θ. -/
def continuedAngle (p : FormalMultilinearSeries ℝ ℂ ℂ) (e : ℕ) (ρ : ℝ) (θ : ℂ) : ℂ :=
  ((ρ:ℂ)^e/(anglePoint θ)^e) * analyticAngular p e ρ (anglePoint θ)

theorem continuedAngle_real {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ t : ℝ, continuedAngle p e ρ t = f (circleMap 0 ρ t) := by
  have hu : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  filter_upwards [analyticAngular_on_unit hp lower,hu] with ρ hρ hr
  intro t
  have hne : (ρ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hn : ‖anglePoint t‖ = 1 := by simp [norm_anglePoint]
  rw [continuedAngle,hρ _ hn,circleMap_zero]
  change _ = f ((ρ:ℂ)*anglePoint t)
  field_simp [anglePoint_ne]
  ring

theorem continuedAngle_multiplicity {p : FormalMultilinearSeries ℝ ℂ ℂ} {e : ℕ} {ρ : ℝ} (hr : 0 < ρ)
    {θ : ℂ} (hG : AnalyticAt ℂ (analyticAngular p e ρ) (anglePoint θ)) :
    analyticMultiplicity (continuedAngle p e ρ) θ = analyticMultiplicity (analyticAngular p e ρ) (anglePoint θ) := by
  let G := analyticAngular p e ρ
  let c (t : ℂ) := (ρ:ℂ)^e/(anglePoint t)^e
  have hc : AnalyticAt ℂ c θ := analyticAt_const.div ((anglePoint_analytic θ).pow e)
    (pow_ne_zero _ (anglePoint_ne _))
  have hn : c θ ≠ 0 := div_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne'))
    (pow_ne_zero _ (anglePoint_ne _))
  have hg : AnalyticAt ℂ (G ∘ anglePoint) θ := hG.comp (anglePoint_analytic θ)
  have ho : hc.order = 0 := hc.order_eq_zero_iff.mpr hn
  have hmul := hc.order_mul hg
  have hchange := multiplicity_change_of_coordinate (anglePoint_analytic θ) (anglePoint_deriv_ne θ) hG
  rw [←hchange]
  change analyticMultiplicity (c * (G ∘ anglePoint)) θ = analyticMultiplicity (G ∘ anglePoint) θ
  rw [analyticMultiplicity_eq (hc.mul hg),analyticMultiplicity_eq hg,hmul,ho,zero_add]

/-- A local inverse in the unit-root packet, centered at a chosen real lift of u.
Only the ratio w/u enters the logarithm. -/
def liftedAngle (t : ℝ) (w : ℂ) : ℂ := t - I * Complex.log (w / anglePoint t)

theorem anglePoint_liftedAngle (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    anglePoint (liftedAngle t w) = w := by
  have hu := anglePoint_ne (t:ℂ)
  unfold liftedAngle
  change exp (((t:ℂ) - I * log (w / anglePoint t))*I) = w
  have heq (x : ℂ) : ((t:ℂ)-I*x)*I = (t:ℂ)*I+x := by rw [sub_mul,mul_right_comm,I_mul_I]; ring
  rw [heq,Complex.exp_add,Complex.exp_log (div_ne_zero hw hu)]
  change anglePoint t * (w / anglePoint t) = w
  field_simp

theorem liftedAngle_upper (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    0 < (liftedAngle t w).im ↔ ‖w‖ < 1 := by
  rw [←upper_iff_inward,anglePoint_liftedAngle t hw]

end MixedLoewner.Analytic
