import MixedLoewner.RadialSpectrum
import MixedLoewner.LocalIndex

/-! # The all-orders mixed index bound for real analytic radial inputs

On a circle of any sufficiently small radius, multiplication of the output
by the `d`th power of the angular variable leaves a polynomial of degree
at most `2d`. Counting its disk roots bounds both signs of the index.
-/
noncomputable section
open Complex Polynomial Filter Set
open scoped Topology
namespace MixedLoewner.Analytic.Radial

private theorem enclosed_le_degree (p : Polynomial ℂ) (r : ℝ) : enclosed p r ≤ p.natDegree := by
  unfold enclosed
  apply (List.length_filter_le _ _).trans
  simpa using p.card_roots'

theorem rotation_invariant_index (bs : List ℂ) {f : ℂ → ℂ} (ha : AnalyticAt ℝ f 0)
    (rot : ∀ z w : ℂ, ‖w‖=1 → f (w*z)=f z)
    (hi : IsolatedZero (mixed bs f)) :
    ∃ k : ℤ, HasLocalIndex (mixed bs f) k ∧ -(bs.length:ℤ) ≤ k ∧ k ≤ (bs.length:ℤ) := by
  obtain ⟨k,hk,_⟩ := exists_unique_localIndex_of_analyticAt (mixed_analyticAt ha bs) hi
  refine ⟨k,hk,?_⟩
  obtain ⟨R,hR,hRa⟩ := Metric.mem_nhds_iff.mp ha.eventually_analyticAt
  obtain ⟨S,hS,hW⟩ := hk
  obtain ⟨_,Z,hZ,hn⟩ := hi
  set r : ℝ := min R (min S Z) / 2
  have hsmall : 0 < min R (min S Z) := lt_min hR (lt_min hS hZ)
  have hr : 0 < r := half_pos hsmall
  have hrsmall : r < min R (min S Z) := half_lt_self hsmall
  have hrR := hrsmall.trans_le (min_le_left _ _)
  have hrS := (hrsmall.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hrZ := (hrsmall.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hf (z : ℂ) (hz : ‖z‖ < R) : AnalyticAt ℝ f z := hRa (by simpa using hz)
  have hm : WeightOn R 0 f := fun z _ w hw => by simpa using rot z w hw
  obtain ⟨p,hp,poly⟩ := circle_polynomial bs hf hm (r:ℂ) (by simpa [abs_of_pos hr] using hrR)
  let F := fun w : ℂ => mixed bs f (w*(r:ℂ))
  have hpoly (w : ℂ) (hw : ‖w‖=1) : w^bs.length*F w = p.eval w := by
    simpa only [F,zpow_zero,one_mul] using poly w hw
  have free (w : ℂ) (hw : ‖w‖=1) : p.eval w ≠ 0 := by
    rw [← hpoly w hw]
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
    have hnw : ‖w*(r:ℂ)‖ = r := by simp [norm_mul,hw,abs_of_pos hr]
    exact mul_ne_zero (pow_ne_zero _ hw0) (hn _ (hnw.symm ▸ hr) (hnw.symm ▸ hrZ))
  have hF : circleWinding F 1 k := by
    simpa [circleWinding,F,circleMap,mul_comm (r:ℂ)] using hW r hr hrS
  have hprod := circleWinding_mul (circleWinding_zpow (r:=1) zero_lt_one bs.length) hF
  have hpW : circleWinding p.eval 1 ((bs.length:ℤ)+k) := (circleWinding_congr_on (fun t =>
    hpoly _ (by simp))).mp hprod
  have kEq := circleWinding_unique hpW (polynomial_circle_winding _ zero_lt_one free)
  have hle := (enclosed_le_degree p 1).trans hp
  omega

private theorem normSq_analytic : AnalyticAt ℝ normSq 0 := by
  have hr := reCLM.analyticAt (0 : ℂ)
  have hi := imCLM.analyticAt (0 : ℂ)
  exact (hr.mul hr).add (hi.mul hi)

/-- A real-analytic complex-valued profile may have arbitrarily high
vanishing order. Its radial composite satisfies the two-sided bound. -/
theorem radial_complex_index (bs : List ℂ) (g : ℝ → ℂ) (hg : AnalyticAt ℝ g 0)
    (hi : IsolatedZero (mixed bs (fun z => g (normSq z)))) :
    ∃ k : ℤ, HasLocalIndex (mixed bs (fun z => g (normSq z))) k ∧
      -(bs.length:ℤ) ≤ k ∧ k ≤ (bs.length:ℤ) := by
  apply rotation_invariant_index bs (hg.comp_of_eq normSq_analytic (by simp)) _ hi
  intro z w hw
  simp [Complex.normSq_eq_norm_sq,norm_mul,hw]

/-- The mixed Loewner bound for every real analytic radial input, with the
ordinary `asComplex`, `mixed`, isolated zero and local index conventions. -/
theorem radial_mixed_index (bs : List ℂ) (g : ℝ → ℝ) (hg : AnalyticAt ℝ g 0)
    (hi : IsolatedZero (mixed bs (asComplex (fun z => g (‖z‖^2))))) :
    ∃ k : ℤ, HasLocalIndex (mixed bs (asComplex (fun z => g (‖z‖^2)))) k ∧
      -(bs.length:ℤ) ≤ k ∧ k ≤ (bs.length:ℤ) := by
  have h := radial_complex_index bs (fun x => (g x : ℂ)) ((ofRealCLM.analyticAt _).comp hg)
  simpa only [Complex.normSq_eq_norm_sq,asComplex] using h (by simpa only [Complex.normSq_eq_norm_sq,asComplex] using hi)

end MixedLoewner.Analytic.Radial
