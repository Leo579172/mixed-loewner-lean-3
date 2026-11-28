import MixedLoewner.RamifiedCoordinate
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Pullback of a weighted profile along the analytic ramified inverse -/
noncomputable section
open Filter
open scoped Topology
namespace MixedLoewner.RamifiedTrace

/-- An analytic tangent-to-identity change of parameter preserves the leading
coefficient of every normalized analytic profile of arbitrary integral order. -/
theorem exists_characteristic_profile {B U : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (hU : AnalyticAt ℝ U 0) (e : ℕ) (he : e ≠ 0) (c : ℝ) (k : ℕ) :
    ∃ V : ℝ → ℝ, AnalyticAt ℝ V 0 ∧ V 0 = U 0 ∧
      ∀ᶠ t in 𝓝 0, (characteristicCoordinate e c B t)^k * V (characteristicCoordinate e c B t)
        = t^k * U t := by
  obtain ⟨g,h0,hg,hd,hi,_,_⟩ := exists_characteristicCoordinate_inverse hB e he c
  have hq : AnalyticAt ℝ (dslope g 0) 0 := by
    obtain ⟨p,hp⟩ := hg
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  have hq0 : dslope g 0 0 = 1 := (dslope_same g 0).trans hd.deriv
  have fac (s : ℝ) : s * dslope g 0 s = g s := by simpa [h0] using sub_smul_dslope g 0 s
  refine ⟨fun s => (dslope g 0 s)^k * U (g s), (hq.pow k).mul (hU.comp_of_eq hg h0), ?_, ?_⟩
  · simp only [h0,hq0,one_pow,one_mul]
  · filter_upwards [hi] with t ht
    rw [← mul_assoc, ← mul_pow, fac, ht]

end MixedLoewner.RamifiedTrace
