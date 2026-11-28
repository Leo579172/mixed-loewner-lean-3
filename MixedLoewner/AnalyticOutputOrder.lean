import MixedLoewner.LowDegree
import MixedLoewner.OuterTaylor
import MixedLoewner.AngularTaylorInner
import MixedLoewner.ChartAssembly

/-! The first nonzero homogeneous degree of the *output* gives an
unconditional lower bound for any isolated real analytic planar field.
The leading term may vanish on real directions. On the inner circle
the Taylor approximation is uniform in the final truncation degree.
On the outer circle the truncation degree is chosen after the radius. -/

noncomputable section
open Complex Polynomial Filter Set Metric
open scoped Topology
namespace MixedLoewner.Analytic

theorem analytic_angular_counts_at_radius {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ}
    (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (hi : IsolatedZero f) {k : ℤ} (hk : HasLocalIndex f k)
    {s : ℝ} (hs : 0 < s)
    (hg : ∀ w : ℂ, ‖w‖ = s → (angularInitial e (fun j => diagonalCoefficients (p j))).eval w ≠ 0) :
    ∃ (N : ℕ) (P : Polynomial ℂ), ((enclosed P 1 : ℤ) = N + k) ∧
      (enclosed P s : ℤ) = (N : ℤ) - e +
        (enclosed (angularInitial e (fun j => diagonalCoefficients (p j))) s : ℤ) := by
  let cs := fun j => diagonalCoefficients (p j)
  let q := angularInitial e cs
  obtain ⟨c,hc,low⟩ := sphere_lower hs q.continuous.continuousOn hg
  have uniform := angularTaylor_uniform_at_radius p hp.radius_pos e hs hc
  obtain ⟨δ,hδ,inner⟩ := Metric.eventually_nhds_iff.mp uniform
  obtain ⟨R,hR,hrel⟩ := taylor_outer_circle_close hp lower hi
  obtain ⟨S,hS,hwind⟩ := taylor_outer_circle_winding hp lower hi
  obtain ⟨T,hT,hkT⟩ := hk
  let ρ := min δ (min R (min S T)) / 2
  have hr : 0 < ρ := half_pos (lt_min hδ (lt_min hR (lt_min hS hT)))
  have hlt : ρ < min δ (min R (min S T)) := half_lt_self (lt_min hδ (lt_min hR (lt_min hS hT)))
  obtain ⟨hd,ha⟩ := lt_min_iff.mp hlt
  obtain ⟨hrR,hb⟩ := lt_min_iff.mp ha
  obtain ⟨hrS,hrT⟩ := lt_min_iff.mp hb
  obtain ⟨N,hN,hw,hclose⟩ :=
    ((eventually_ge_atTop e).and ((hwind ρ hr hrS).and (hrel ρ hr hrR))).exists
  refine ⟨N,angularPolynomial e N cs ρ,?_⟩
  apply angular_counts_at_radius hN cs hr hs hg _ _ ((hw k).mp (hkT ρ hr hrT))
  · intro w hw
    have hn : w ≠ 0 := by intro h; simp [h] at hw; linarith
    have hpow : w^(N-e) ≠ 0 := pow_ne_zero _ hn
    have eq : (angularPolynomial e N cs ρ).eval w - w^(N-e)*q.eval w =
        w^(N-e)*((angularPolynomial e N cs ρ).eval w / w^(N-e) - q.eval w) := by
      field_simp
    have hbnd := inner (y := ρ) (by simpa [Real.dist_eq,abs_of_pos hr] using hd) N hN w hw
    have herr : ‖(angularPolynomial e N cs ρ).eval w / w^(N-e) - q.eval w‖ < c := by
      simpa [q,cs,angularInitial,eval_comp] using hbnd
    change ‖(angularPolynomial e N cs ρ).eval w - w^(N-e)*q.eval w‖ < ‖w^(N-e)*q.eval w‖
    rw [eq, norm_mul, norm_mul]
    exact mul_lt_mul_of_pos_left (herr.trans_le (low w hw)) (norm_pos_iff.mpr hpow)
  · intro z hz heq
    have hcl := hclose z hz
    change ‖finiteCoordinateForm e N cs z - f z‖ < ‖f z‖ at hcl
    simp [heq] at hcl

theorem analytic_index_lower_at_inner_radius {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ}
    (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (hi : IsolatedZero f) {k : ℤ} (hk : HasLocalIndex f k)
    {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hg : ∀ w : ℂ, ‖w‖ = s → (angularInitial e (fun j => diagonalCoefficients (p j))).eval w ≠ 0) :
    (enclosed (angularInitial e (fun j => diagonalCoefficients (p j))) s : ℤ) - e ≤ k := by
  obtain ⟨_,P,h1,h2⟩ := analytic_angular_counts_at_radius hp lower hi hk hs hg
  have hm := enclosed_mono P hs1.le
  omega

theorem analytic_index_lower_by_output_order {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ}
    (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (first : ∃ z : ℂ, p e (fun _ => z) ≠ 0) (hi : IsolatedZero f)
    {k : ℤ} (hk : HasLocalIndex f k) : -(e : ℤ) ≤ k := by
  have first' : ∃ z : ℂ, realCoordinateForm e (diagonalCoefficients (p e)) z ≠ 0 := by
    obtain ⟨z,hz⟩ := first
    exact ⟨z, by simpa [←diagonal_eq_realCoordinateForm] using hz⟩
  obtain ⟨s,hs,hs1,hg⟩ := angularInitial_gap (cs := fun j => diagonalCoefficients (p j)) first'
  have h := analytic_index_lower_at_inner_radius hp lower hi hk hs hs1 hg
  omega

/-- The weak mixed bound for every analytic output whose first nonzero
Taylor term has degree at most the differential order. -/
theorem mixed_bound_of_output_order {u : ℂ → ℝ} (bs : List ℂ)
    {p : FormalMultilinearSeries ℝ ℂ ℂ} (hp : HasFPowerSeriesAt (mixed bs (asComplex u)) p 0)
    {e : ℕ} (hed : e ≤ bs.length) (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (first : ∃ z : ℂ, p e (fun _ => z) ≠ 0)
    (hi : IsolatedZero (mixed bs (asComplex u))) :
    ∃ k : ℤ, HasLocalIndex (mixed bs (asComplex u)) k ∧ -(bs.length : ℤ) ≤ k := by
  obtain ⟨k,hk,_⟩ := exists_unique_localIndex_of_analyticAt hp.analyticAt hi
  exact ⟨k,hk,(neg_le_neg (Nat.cast_le.mpr hed)).trans
    (analytic_index_lower_by_output_order hp lower first hi hk)⟩

/-- The remaining geometric realization needed for the weak bound concerns
only outputs of degree e>d. This supplies the full high-order comparison
charts and their angular identity, with the index of the actual field. -/
def HighOrderGeometry : Prop :=
  ∀ (u : ℂ → ℝ) (bs : List ℂ), AnalyticAt ℝ u 0 → bs ≠ [] → (∀ β ∈ bs, ‖β‖ < 1) →
    IsolatedZero (mixed bs (asComplex u)) → ∀ (p : FormalMultilinearSeries ℝ ℂ ℂ),
    HasFPowerSeriesAt (mixed bs (asComplex u)) p 0 → ∀ e : ℕ, bs.length < e →
    (∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0) → (∃ z : ℂ, p e (fun _ => z) ≠ 0) →
    ∀ k : ℤ, HasLocalIndex (mixed bs (asComplex u)) k → Nonempty (ChartAssembly.HighCharts bs.length k)

theorem mixed_of_highOrderGeometry (geom : HighOrderGeometry) : MixedIndexBound := by
  intro u bs hu hne hadm hi
  obtain ⟨p,hp⟩ := mixed_analyticAt ((Complex.ofRealCLM.analyticAt _).comp hu) bs
  obtain ⟨e,_,hf,hl⟩ := exists_first_nonzero_diagonal hp hi
  by_cases he : e ≤ bs.length
  · exact mixed_bound_of_output_order bs hp he hl hf hi
  · obtain ⟨k,hk,_⟩ := exists_unique_mixed_localIndex hu bs hi
    obtain ⟨charts⟩ := geom u bs hu hne hadm hi p hp e (lt_of_not_ge he) hl hf k hk
    exact ⟨k,hk,charts.toData.ordinary⟩

end MixedLoewner.Analytic
