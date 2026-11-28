import MixedLoewner.AnalyticOutputOrder

/-! Symmetry of the output-degree estimate under complex conjugation. -/
noncomputable section
open Complex
open scoped ComplexConjugate
namespace MixedLoewner.Analytic

theorem analytic_index_bounds_by_output_order {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ}
    (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (first : ∃ z : ℂ, p e (fun _ => z) ≠ 0) (hi : IsolatedZero f)
    {k : ℤ} (hk : HasLocalIndex f k) : -(e : ℤ) ≤ k ∧ k ≤ (e : ℤ) := by
  refine ⟨analytic_index_lower_by_output_order hp lower first hi hk, ?_⟩
  let q := conjCLE.toContinuousLinearMap.compFormalMultilinearSeries p
  have hp' : HasFPowerSeriesAt (fun z => conj (f z)) q 0 := by
    obtain ⟨r,hr⟩ := hp
    exact ⟨r,conjCLE.toContinuousLinearMap.comp_hasFPowerSeriesOnBall hr⟩
  have lower' (j : ℕ) (hj : j < e) (z : ℂ) : q j (fun _ => z) = 0 := by
    change conj (p j (fun _ => z)) = 0
    simp [lower j hj z]
  obtain ⟨w,hw⟩ := first
  have hq : q e (fun _ => w) ≠ 0 := by change conj _ ≠ 0; simpa using hw
  have hi' : IsolatedZero (fun z => conj (f z)) := by
    obtain ⟨hz,R,hR,hn⟩ := hi
    exact ⟨by simp [hz],R,hR,fun z hpos hsmall => by simpa using hn z hpos hsmall⟩
  have h := analytic_index_lower_by_output_order hp' lower' ⟨w,hq⟩ hi' (localIndex_conj hk)
  omega

end MixedLoewner.Analytic
