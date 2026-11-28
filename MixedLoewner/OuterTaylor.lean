import MixedLoewner.AngularPolynomialFamily
import MixedLoewner.Perturbation

/-! # Uniform Taylor approximation on a fixed outer circle

The truncation order can be chosen *after* the radius. Uniform convergence
on a fixed smaller disk follows from convergence of the real multilinear
power series. On an individual zero-free circle, its minimum norm converts
the absolute approximation to relative approximation and preserves winding.
-/
noncomputable section
open Complex Filter Set Metric
open scoped Topology
namespace MixedLoewner.Analytic

/-- An isolated analytic output has a first nonzero homogeneous diagonal, even
for a nonsymmetric choice of multilinear coefficients. -/
theorem exists_first_nonzero_diagonal {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) (hi : IsolatedZero f) :
    ∃ e : ℕ, 0 < e ∧ (∃ z : ℂ, p e (fun _ => z) ≠ 0) ∧
      ∀ i < e, ∀ z : ℂ, p i (fun _ => z) = 0 := by
  classical
  have hex : ∃ n : ℕ, ∃ z : ℂ, p n (fun _ => z) ≠ 0 := by
    by_contra h
    push_neg at h
    have he : ∀ᶠ z : ℂ in 𝓝 0, f z = 0 := by
      filter_upwards [hp.eventually_hasSum] with z hz
      simp only [h,zero_add] at hz
      exact hz.unique hasSum_zero
    obtain ⟨R,hR,hball⟩ := Metric.eventually_nhds_iff.mp he
    obtain ⟨_,T,hT,hn⟩ := hi
    let r := min R T/2
    have hr : 0 < r := half_pos (lt_min hR hT)
    have hrs : r < min R T := half_lt_self (lt_min hR hT)
    have hz : ‖(r:ℂ)‖ = r := by simp [abs_of_pos hr]
    exact hn r (by rwa [hz]) (by rw [hz]; exact (lt_min_iff.mp hrs).2)
      (hball (y := (r:ℂ)) (by simpa [abs_of_pos hr] using (lt_min_iff.mp hrs).1))
  let e := Nat.find hex
  have hw : ∃ z : ℂ, p e (fun _ => z) ≠ 0 := Nat.find_spec hex
  refine ⟨e, Nat.pos_of_ne_zero (fun he => ?_), hw, fun i hi' z => ?_⟩
  · obtain ⟨z,hz⟩ := hw
    rw [he] at hz
    exact hz ((hp.coeff_zero _).trans hi.1)
  · exact Classical.byContradiction (fun hn => Nat.find_min hex hi' ⟨z,hn⟩)

theorem finiteCoordinateForm_eq_partialSum (p : FormalMultilinearSeries ℝ ℂ ℂ) {e N : ℕ}
    (he : e ≤ N) (hlower : ∀ i < e, ∀ z : ℂ, p i (fun _ => z) = 0) :
    finiteCoordinateForm e N (fun j => diagonalCoefficients (p j)) = p.partialSum (N+1) := by
  funext z
  let F (i : ℕ) := p i (fun _ => z)
  have h : N + 1 = e + (N-e+1) := by omega
  change _ = ∑ i ∈ Finset.range (N+1), F i
  rw [h, Finset.sum_range_add]
  have hzero : ∑ i ∈ Finset.range e, F i = 0 := Finset.sum_eq_zero
    (fun i hi => hlower i (Finset.mem_range.mp hi) z)
  rw [hzero,zero_add]
  exact Finset.sum_congr rfl fun i _ => (diagonal_eq_realCoordinateForm (p (e+i)) z).symm

/-- The error is uniformly small on a fixed open disk, for every sufficiently
large upper degree N, with coefficients of index less than e omitted. -/
theorem taylor_outer_uniform {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ}
    (hlower : ∀ i < e, ∀ z : ℂ, p i (fun _ => z) = 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ z : ℂ, ‖z‖ < R →
      ‖finiteCoordinateForm e N (fun j => diagonalCoefficients (p j)) z - f z‖ < ε := by
  obtain ⟨r, h⟩ := hp
  obtain ⟨R,hR,hRr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h.r_pos
  refine ⟨(R:ℝ), NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hR), fun ε hε => ?_⟩
  obtain ⟨N₀,hN⟩ := Filter.eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp (h.tendstoUniformlyOn hRr)) ε hε)
  filter_upwards [eventually_ge_atTop (max N₀ e)] with N htop
  intro z hz
  rw [finiteCoordinateForm_eq_partialSum p ((le_max_right _ _).trans htop) hlower]
  have hball : z ∈ ball (0:ℂ) R := by simpa using hz
  have hn := hN (N+1) (by omega) z hball
  simpa only [zero_add, ← dist_eq_norm, dist_comm] using hn

private theorem taylor_circle_min {f : ℂ → ℂ} (hi : IsolatedZero f)
    (ha : AnalyticAt ℝ f 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r < R →
      (Continuous (fun t => f (circleMap 0 r t))) ∧
      ∃ m : ℝ, 0 < m ∧ ∀ z : ℂ, ‖z‖ = r → m ≤ ‖f z‖ := by
  obtain ⟨_,r₀,hr₀,hn⟩ := hi
  obtain ⟨r₁,hr₁,hc⟩ := Metric.eventually_nhds_iff.mp ha.eventually_continuousAt
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, fun r hr hrr => ?_⟩
  have hcircle : ContinuousOn f (sphere (0:ℂ) r) := by
    intro z hz
    have hnz : ‖z‖ = r := by simpa using hz
    exact (hc (by simpa [hnz] using (lt_min_iff.mp hrr).2 : dist z 0 < r₁)).continuousWithinAt
  refine ⟨hcircle.comp_continuous (by unfold circleMap; fun_prop) (fun t => circleMap_mem_sphere 0 hr.le t),?_⟩
  obtain ⟨z,hz,hm⟩ := (isCompact_sphere (0:ℂ) r).exists_isMinOn
    ⟨_, circleMap_mem_sphere 0 hr.le 0⟩ hcircle.norm
  have hnz : ‖z‖ = r := by simpa using hz
  refine ⟨‖f z‖,norm_pos_iff.mpr (hn z (hnz ▸ hr) (hnz ▸ (lt_min_iff.mp hrr).1)),?_⟩
  exact fun w hw => hm (show w ∈ sphere (0:ℂ) r by simpa using hw)

/-- On every fixed sufficiently small positive radius the Taylor approximation
eventually has relative error less than one. -/
theorem taylor_outer_circle_close {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ}
    (hlower : ∀ i < e, ∀ z : ℂ, p i (fun _ => z) = 0) (hi : IsolatedZero f) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r < R → ∀ᶠ N : ℕ in atTop,
      ∀ z : ℂ, ‖z‖ = r →
        ‖finiteCoordinateForm e N (fun j => diagonalCoefficients (p j)) z - f z‖ < ‖f z‖ := by
  obtain ⟨r₀,hr₀,hunif⟩ := taylor_outer_uniform hp hlower
  obtain ⟨r₁,hr₁,hcircle⟩ := taylor_circle_min hi hp.analyticAt
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, fun r hr hrr => ?_⟩
  obtain ⟨_,m,hm,hl⟩ := hcircle r hr (lt_min_iff.mp hrr).2
  filter_upwards [hunif m hm] with N hN
  exact fun z hz => (hN z (hz ▸ (lt_min_iff.mp hrr).1)).trans_le (hl z hz)

/-- For every fixed small radius, every sufficiently long truncation gives
the winding of the original analytic circle, for every integer k. -/
theorem taylor_outer_circle_winding {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ}
    (hlower : ∀ i < e, ∀ z : ℂ, p i (fun _ => z) = 0) (hi : IsolatedZero f) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r < R → ∀ᶠ N : ℕ in atTop, ∀ k : ℤ,
      circleWinding f r k ↔
        circleWinding (finiteCoordinateForm e N (fun j => diagonalCoefficients (p j))) r k := by
  obtain ⟨r₀,hr₀,hclose⟩ := taylor_outer_circle_close hp hlower hi
  obtain ⟨r₁,hr₁,hcircle⟩ := taylor_circle_min hi hp.analyticAt
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, fun r hr hrr => ?_⟩
  filter_upwards [hclose r hr (lt_min_iff.mp hrr).1, eventually_ge_atTop e] with N hN he
  intro k
  apply circleWinding_iff_of_close (hcircle r hr (lt_min_iff.mp hrr).2).1
  · rw [finiteCoordinateForm_eq_partialSum p he hlower]
    exact (p.partialSum_continuous (N+1)).comp (by unfold circleMap; fun_prop)
  · exact fun t => hN _ (by simp [abs_of_pos hr])

end MixedLoewner.Analytic
