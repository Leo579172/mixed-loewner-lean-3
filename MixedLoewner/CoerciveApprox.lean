import MixedLoewner.LeadingTerm

/-! # Reduction to a polynomial at a coercive analytic zero

A jet whose mixed output agrees to one order beyond a power lower bound
preserves the isolated zero and its local winding. -/

noncomputable section
open Complex Filter Asymptotics
open scoped Topology
namespace MixedLoewner.Analytic

theorem closeOutput_of_power_bounds {f g : ℂ → ℂ} {a : ℕ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ᶠ z in 𝓝 0, ContinuousAt f z) (hg : ∀ᶠ z in 𝓝 0, ContinuousAt g z)
    (hb : ∀ᶠ z in 𝓝 0, c * ‖z‖^a ≤ ‖f z‖)
    (he : (fun z => f z - g z) =O[𝓝 0] (fun z : ℂ => ‖z‖^(a+1))) :
    CloseOutput f g := by
  obtain ⟨C,hC,hE⟩ := he.exists_pos
  have all : ∀ᶠ z : ℂ in 𝓝 0, ContinuousAt f z ∧ ContinuousAt g z ∧
      c * ‖z‖^a ≤ ‖f z‖ ∧ ‖g z - f z‖ ≤ C * ‖z‖^(a+1) := by
    filter_upwards [hf,hg,hb,hE.bound] with z h1 h2 h3 h4
    refine ⟨h1, h2, h3, ?_⟩
    rw [norm_sub_rev]
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg z) _)] using h4
  obtain ⟨r,hr,hrb⟩ := Metric.eventually_nhds_iff.mp all
  exact closeOutput_of_higher_order a hr hc hC.le
    (fun z _ hz => hrb (by simpa using hz))

/-- A polynomial output jet at precision `a+1` is sufficient at a zero
whose analytic mixed output has a power lower estimate of order `a`. -/
theorem mixed_bound_of_coercive_jet
    (hp : PolynomialMixedBound) {u : ℂ → ℝ} {bs : List ℂ} {a : ℕ}
    (hu : AnalyticAt ℝ u 0) (hn : bs ≠ []) (hb : ∀ β ∈ bs, ‖β‖ < 1)
    (hz : mixed bs (asComplex u) 0 = 0)
    (hl : ∃ c : ℝ, 0 < c ∧ ∀ᶠ z in 𝓝 0, c * ‖z‖^a ≤ ‖mixed bs (asComplex u) z‖)
    (hj : ∃ terms, mixed bs (asComplex (polynomialInput terms)) 0 = mixed bs (asComplex u) 0 ∧
      (fun z => mixed bs (asComplex u) z - mixed bs (asComplex (polynomialInput terms)) z)
        =O[𝓝 0] (fun z : ℂ => ‖z‖^(a+1))) :
    ∃ k : ℤ, HasLocalIndex (mixed bs (asComplex u)) k ∧ -(bs.length : ℤ) ≤ k := by
  obtain ⟨c,hc,lower⟩ := hl
  obtain ⟨terms,h0,hjet⟩ := hj
  have huC : AnalyticAt ℝ (asComplex u) 0 := (Complex.ofRealCLM.analyticAt _).comp hu
  have htC : AnalyticAt ℝ (asComplex (polynomialInput terms)) 0 :=
    (Complex.ofRealCLM.analyticAt _).comp (polynomialInput_analyticAt terms 0)
  have close := closeOutput_of_power_bounds hc (mixed_analyticAt huC bs).eventually_continuousAt
    (mixed_analyticAt htC bs).eventually_continuousAt lower hjet
  obtain ⟨k,hk,hi⟩ := hp terms bs hn hb (isolatedZero_of_close (h0.trans hz) close)
  exact ⟨k, (hasLocalIndex_iff_of_close close).mpr hk, hi⟩

end MixedLoewner.Analytic
