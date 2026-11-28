import MixedLoewner.MixedJets
import MixedLoewner.TaylorPolynomial
import MixedLoewner.PowerSeriesJet
import MixedLoewner.CoerciveApprox

/-! # Taylor polynomials of the input preserve coercive isolated indices

For an operator of order `d`, truncating the real-valued analytic input after
degree `a+d` preserves the mixed output through degree `a`. A power lower
bound for the mixed output converts this into winding stability. -/

noncomputable section
open Complex Filter Asymptotics
open scoped Topology
namespace MixedLoewner.Analytic

/-- Finite real bivariate Taylor polynomials of the input approximate its actual
mixed differential to arbitrarily prescribed order. -/
theorem exists_mixed_polynomial_jet {u : ℂ → ℝ} (hu : AnalyticAt ℝ u 0)
    (bs : List ℂ) (a : ℕ) :
    ∃ terms, mixed bs (asComplex (polynomialInput terms)) 0 = mixed bs (asComplex u) 0 ∧
      (fun z => mixed bs (asComplex u) z - mixed bs (asComplex (polynomialInput terms)) z)
        =O[𝓝 0] (fun z : ℂ => ‖z‖^(a+1)) := by
  obtain ⟨p, hp⟩ := hu
  let L := a + bs.length + 1
  obtain ⟨terms, hterms⟩ := exists_polynomialInput_partialSum p L
  refine ⟨terms, ?_⟩
  rw [hterms]
  have hu' := mixed_hasFPowerSeriesAt (asComplex_hasFPowerSeriesAt hp) bs
  have ht := mixed_hasFPowerSeriesAt (asComplex_hasFPowerSeriesAt
    (PowerSeriesJet.hasFPowerSeriesAt_partialSum p L)) bs
  have agree := PowerSeriesJet.sameJet (a := a) hu' ht (fun n hn => by
    apply mixedSeries_congr
    have hk : n+bs.length < L := by dsimp [L]; omega
    simp only [ContinuousLinearMap.compFormalMultilinearSeries_apply, PowerSeriesJet.truncate, hk, if_true])
  exact ⟨agree.1.symm, agree.2⟩

/-- At every germ with a power lower bound, the polynomial mixed conjecture
alone implies the analytic assertion for this germ. -/
theorem mixed_bound_of_polynomial_of_power_lower
    (hp : PolynomialMixedBound) {u : ℂ → ℝ} {bs : List ℂ} {a : ℕ}
    (hu : AnalyticAt ℝ u 0) (hn : bs ≠ []) (hb : ∀ β ∈ bs, ‖β‖ < 1)
    (hz : mixed bs (asComplex u) 0 = 0)
    (hl : ∃ c : ℝ, 0 < c ∧ ∀ᶠ z in 𝓝 0, c * ‖z‖^a ≤ ‖mixed bs (asComplex u) z‖) :
    ∃ k : ℤ, HasLocalIndex (mixed bs (asComplex u)) k ∧ -(bs.length : ℤ) ≤ k :=
  mixed_bound_of_coercive_jet hp hu hn hb hz hl (exists_mixed_polynomial_jet hu bs a)

/-- The isolated-zero version of the real analytic Łojasiewicz power inequality. -/
def IsolatedPowerLowerBound : Prop :=
  ∀ (f : ℂ → ℂ), AnalyticAt ℝ f 0 → IsolatedZero f →
    ∃ (a : ℕ) (c : ℝ), 0 < c ∧ ∀ᶠ z in 𝓝 0, c * ‖z‖^a ≤ ‖f z‖

/-- Conditional only on the specified isolated-zero power inequality, the
analytic conjecture is equivalent to its restriction to finite real polynomials. -/
theorem mixedIndexBound_iff_polynomial_of_power_lower (hL : IsolatedPowerLowerBound) :
    MixedIndexBound ↔ PolynomialMixedBound := by
  refine ⟨polynomialMixedBound_of_analytic, ?_⟩
  intro hp u bs hu hn hb hz
  have huC : AnalyticAt ℝ (asComplex u) 0 := (Complex.ofRealCLM.analyticAt _).comp hu
  obtain ⟨a,c,hc,he⟩ := hL _ (mixed_analyticAt huC bs) hz
  exact mixed_bound_of_polynomial_of_power_lower hp hu hn hb hz.1 ⟨c,hc,he⟩

end MixedLoewner.Analytic
