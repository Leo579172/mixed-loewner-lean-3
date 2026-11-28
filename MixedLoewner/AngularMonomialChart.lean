import MixedLoewner.UpperAngularCoordinate
import MixedLoewner.SemidiskCrossings

/-! # The monomial comparison in an actual analytic angular chart

A noncritical analytic coordinate h maps the real axis to the unit circle.
The first angular form gives the exact exponent m as its root multiplicity
at h(0). After one constant normalization, its angular Taylor perturbation
satisfies the strict monomial comparison on arbitrarily small chart circles.
-/
noncomputable section
open Complex Polynomial Set Metric Filter
open scoped BigOperators Topology
namespace MixedLoewner.Analytic

def chartOutput (p : FormalMultilinearSeries ℝ ℂ ℂ) (e : ℕ) (h : ℂ → ℂ) (c : ℂ)
    (ρ : ℝ) (z : ℂ) : ℂ :=
  analyticAngular p e ρ (h z) / (h z)^e / c

/-- Exact factorization of the limiting angular form in the local chart,
including the denominator h(z)^e from dehomogenization. -/
theorem angular_chart_factor (Q : Polynomial ℂ) (hQ : Q ≠ 0) (e : ℕ)
    {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (hd : deriv h 0 ≠ 0) (h0 : h 0 ≠ 0) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v 0 ∧ v 0 ≠ 0 ∧
      ∀ z : ℂ, Q.eval (h z) / (h z)^e = z^(Q.roots.count (h 0))*v z := by
  let m := Q.rootMultiplicity (h 0)
  obtain ⟨P,hP,hn⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ (h 0)
  have hp0 : P.eval (h 0) ≠ 0 := fun he => hn ((Polynomial.dvd_iff_isRoot).mpr he)
  obtain ⟨s,hs⟩ := hh
  have hds := hs.has_fpower_series_dslope_fslope.analyticAt
  let v (z : ℂ) := (dslope h 0 z)^m * P.eval (h z) / (h z)^e
  have hpA := (polynomial_eval_analyticAt P _).comp hs.analyticAt
  refine ⟨v,((hds.pow m).mul hpA).div (hs.analyticAt.pow e) (pow_ne_zero _ h0),?_,?_⟩
  · exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by simpa using hd)) hp0) (pow_ne_zero _ h0)
  · intro z
    rw [Polynomial.count_roots]
    conv_lhs => rw [hP]
    simp only [eval_mul,eval_pow,eval_sub,eval_X,eval_C]
    have he : z * dslope h 0 z = h z-h 0 := by simpa using sub_smul_dslope h 0 z
    rw [←he,mul_pow]
    dsimp [v,m]
    ring

/-- The transverse coefficient of the angular form in the analytic coordinate h.
The limit is along the punctured complex neighborhood of the origin. -/
def angularLeading (Q : Polynomial ℂ) (e : ℕ) (h : ℂ → ℂ) : ℂ :=
  limUnder (𝓝[≠] (0:ℂ)) (fun z => Q.eval (h z) / (h z)^e / z^(Q.roots.count (h 0)))

theorem angularLeading_eq_of_factor {Q : Polynomial ℂ} {e : ℕ} {h v : ℂ → ℂ}
    (hv : ContinuousAt v 0) (hfac : ∀ z : ℂ, Q.eval (h z) / (h z)^e =
      z^(Q.roots.count (h 0))*v z) : angularLeading Q e h = v 0 := by
  apply Filter.Tendsto.limUnder_eq
  apply (hv.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin (s := ({0}ᶜ : Set ℂ))] with z hz
  have hn : z ≠ 0 := hz
  rw [hfac]
  field_simp

/-- Every prescribed chart radius bound contains a circle on which the actual
analytic fields satisfy the Rouché estimate required by the crossing identity. -/
theorem angular_chart_comparison_with_coefficient (p : FormalMultilinearSeries ℝ ℂ ℂ) (hp : 0 < p.radius)
    (e : ℕ) (hQ : initialAngular p e ≠ 0) {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0)
    (hd : deriv h 0 ≠ 0) (hu : ‖h 0‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    let m := (initialAngular p e).roots.count (h 0)
    ∃ (c : ℂ) (r : ℝ), c = angularLeading (initialAngular p e) e h ∧ c ≠ 0 ∧ 0 < r ∧ r < ε ∧
      ∀ᶠ ρ : ℝ in 𝓝 0, AnalyticOnNhd ℂ (chartOutput p e h c ρ) (closedBall 0 r) ∧
        ∀ z : ℂ, ‖z‖ = r → ‖chartOutput p e h c ρ z - z^m‖ < ‖z^m‖ := by
  let Q := initialAngular p e
  let m := Q.roots.count (h 0)
  have hu0 : h 0 ≠ 0 := by intro he; simp [he] at hu
  obtain ⟨v,hv,hv0,hfac⟩ := angular_chart_factor Q hQ e hh hd hu0
  let c := v 0
  have hc : c ≠ 0 := hv0
  have vc : ContinuousAt (fun z => ‖v z/c-1‖) 0 :=
    ((hv.continuousAt.div_const c).sub continuousAt_const).norm
  have hvnear : ∀ᶠ z in 𝓝 0, ‖v z/c-1‖ < 1/2 :=
    vc.eventually_lt continuousAt_const (by simp [c,hv0])
  have cn := hh.continuousAt.norm
  have hlo : ∀ᶠ z in 𝓝 0, 1/2 < ‖h z‖ := continuousAt_const.eventually_lt cn (by rw [hu]; norm_num)
  have hhi : ∀ᶠ z in 𝓝 0, ‖h z‖ < 2 := cn.eventually_lt continuousAt_const (by simp [hu])
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp (hh.eventually_analyticAt.and (hlo.and (hhi.and hvnear)))
  let r := min δ ε / 2
  have hr : 0 < r := half_pos (lt_min hδ hε)
  have hrδ : r < δ := (half_lt_self (lt_min hδ hε)).trans_le (min_le_left _ _)
  have hre : r < ε := (half_lt_self (lt_min hδ hε)).trans_le (min_le_right _ _)
  have small (z : ℂ) (hz : ‖z‖ ≤ r) := hnear (y := z)
    (by simpa using hz.trans_lt hrδ : dist z 0 < δ)
  let tol := ((1/2:ℝ)^e * ‖c‖) * (r^m/2)
  have ht : 0 < tol := by dsimp [tol]; positivity
  have hfield := analyticAngular_uniform p hp e (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)≤2) ht
  have hhol := analyticAngular_holomorphic p hp e (S := 3) (by norm_num : (0:ℝ)<1/4)
  refine ⟨c,r,(angularLeading_eq_of_factor hv.continuousAt hfac).symm,hc,hr,hre,?_⟩
  filter_upwards [hfield,hhol] with ρ hρ hhρ
  constructor
  · intro z hz
    obtain ⟨ha,hl,hu',_⟩ := small z (by simpa using hz)
    have hn : h z ≠ 0 := norm_pos_iff.mp (by linarith)
    exact (((hhρ (h z) ⟨by linarith,by linarith⟩).comp ha).div (ha.pow e) (pow_ne_zero _ hn)).div
      analyticAt_const hc
  · intro z hz
    obtain ⟨_,hl,hu',hv'⟩ := small z hz.le
    have hden : ((1/2:ℝ)^e * ‖c‖) ≤ ‖h z‖^e * ‖c‖ := by gcongr
    have hpos : 0 < ‖h z‖^e*‖c‖ := mul_pos (pow_pos (by linarith) _) (norm_pos_iff.mpr hc)
    have herr : ‖(analyticAngular p e ρ (h z) - Q.eval (h z)) / (h z)^e / c‖ < r^m/2 := by
      simp only [norm_div,norm_mul,norm_pow,div_div]
      apply (div_lt_iff₀ hpos).mpr
      apply (hρ _ hl.le hu'.le).trans_le
      dsimp [tol]
      rw [mul_comm (r^m/2)]
      exact mul_le_mul_of_nonneg_right hden (by positivity)
    have hinit : ‖Q.eval (h z)/(h z)^e/c - z^m‖ < r^m/2 := by
      rw [hfac z]
      have he : z^m*v z/c - z^m = z^m*(v z/c-1) := by ring
      change ‖z^m*v z/c-z^m‖ < _
      rw [he,norm_mul,norm_pow,hz]
      have h := mul_lt_mul_of_pos_left hv' (pow_pos hr m)
      linarith
    change ‖chartOutput p e h c ρ z - z^m‖ < ‖z^m‖
    have he : chartOutput p e h c ρ z - z^m =
        (analyticAngular p e ρ (h z) - Q.eval (h z))/(h z)^e/c +
        (Q.eval (h z)/(h z)^e/c-z^m) := by unfold chartOutput; ring
    rw [he,norm_pow,hz]
    apply (norm_add_le _ _).trans_lt
    linarith

theorem angular_chart_comparison (p : FormalMultilinearSeries ℝ ℂ ℂ) (hp : 0 < p.radius)
    (e : ℕ) (hQ : initialAngular p e ≠ 0) {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0)
    (hd : deriv h 0 ≠ 0) (hu : ‖h 0‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    let m := (initialAngular p e).roots.count (h 0)
    ∃ (c : ℂ) (r : ℝ), c ≠ 0 ∧ 0 < r ∧ r < ε ∧
      ∀ᶠ ρ : ℝ in 𝓝 0, AnalyticOnNhd ℂ (chartOutput p e h c ρ) (closedBall 0 r) ∧
        ∀ z : ℂ, ‖z‖ = r → ‖chartOutput p e h c ρ z - z^m‖ < ‖z^m‖ := by
  obtain ⟨c,r,_,hc,hr,he,h⟩ := angular_chart_comparison_with_coefficient p hp e hQ hh hd hu hε
  exact ⟨c,r,hc,hr,he,h⟩

end MixedLoewner.Analytic
