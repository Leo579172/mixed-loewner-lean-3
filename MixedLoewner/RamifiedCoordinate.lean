import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Analytic inverse of the ramified characteristic coordinate -/
noncomputable section
open Filter
open scoped Topology
namespace MixedLoewner.RamifiedTrace

/-- A ramified horizontal coordinate along an analytic center `t^(e+1) B(t)`. -/
def characteristicCoordinate (e : ℕ) (c : ℝ) (B : ℝ → ℝ) (t : ℝ) : ℝ :=
  t * (1 + c*t*B t) ^ (e : ℝ)⁻¹

theorem characteristicCoordinate_analytic {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (e : ℕ) (c : ℝ) : AnalyticAt ℝ (characteristicCoordinate e c B) 0 ∧
      HasDerivAt (characteristicCoordinate e c B) 1 0 := by
  let U (t : ℝ) := 1+c*t*B t
  have hU : AnalyticAt ℝ U 0 := analyticAt_const.add ((analyticAt_const.mul analyticAt_id).mul hB)
  have hpos : 0 < U 0 := by simp [U]
  have hnear : ∀ᶠ t in 𝓝 0, 0 < U t := hU.continuousAt.eventually (lt_mem_nhds hpos)
  have hr : AnalyticAt ℝ (fun t => U t ^ (e : ℝ)⁻¹) 0 := by
    have ha : AnalyticAt ℝ (fun t => Real.exp (Real.log (U t) * (e : ℝ)⁻¹)) 0 :=
      analyticAt_rexp.comp ((hU.log hpos).mul analyticAt_const)
    exact ha.congr (hnear.mono (fun t ht => (Real.rpow_def_of_pos ht _).symm))
  refine ⟨analyticAt_id.mul hr, ?_⟩
  simpa [U,characteristicCoordinate] using (hasDerivAt_id (0:ℝ)).mul hr.differentiableAt.hasDerivAt

/-- The new parameter solves the defining ramified equation on a full real
neighborhood, and the coordinate transition has a two-sided analytic inverse. -/
theorem exists_characteristicCoordinate_inverse {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (e : ℕ) (he : e ≠ 0) (c : ℝ) :
    ∃ g : ℝ → ℝ, g 0 = 0 ∧ AnalyticAt ℝ g 0 ∧ HasDerivAt g 1 0 ∧
      (∀ᶠ t in 𝓝 0, g (characteristicCoordinate e c B t) = t) ∧
      (∀ᶠ t in 𝓝 0, characteristicCoordinate e c B (g t) = t) ∧
      ∀ᶠ t in 𝓝 0, (characteristicCoordinate e c B t)^e = t^e + c*t^(e+1)*B t := by
  let f := characteristicCoordinate e c B
  have h0 : f 0 = 0 := by simp [f, characteristicCoordinate]
  obtain ⟨ha,hd⟩ := characteristicCoordinate_analytic hB e c
  have hs : HasStrictDerivAt f 1 0 := (ha.contDiffAt (n := 1)).hasStrictDerivAt' hd le_rfl
  have hF := hs.hasStrictFDerivAt_equiv (by norm_num : (1:ℝ) ≠ 0)
  let g := hs.localInverse f 1 0 (by norm_num)
  have hg : AnalyticAt ℝ g (f 0) := (hF.toPartialHomeomorph f).analyticAt_symm'
    hF.mem_toPartialHomeomorph_source ha hF.hasFDerivAt.fderiv
  refine ⟨g, by simpa only [h0] using hF.localInverse_apply_image, by simpa only [h0] using hg,
    ?_, hF.eventually_left_inverse, ?_, ?_⟩
  · simpa only [h0, inv_one] using (hs.to_localInverse (by norm_num) : HasStrictDerivAt g 1⁻¹ (f 0)).hasDerivAt
  · simpa only [h0] using hF.eventually_right_inverse
  · have hu : ContinuousAt (fun t : ℝ => 1+c*t*B t) 0 := by fun_prop (disch := exact hB.continuousAt)
    have hpos : 0 < 1+c*0*B 0 := by simp
    filter_upwards [hu.eventually (lt_mem_nhds hpos)] with t ht
    rw [characteristicCoordinate, mul_pow, Real.rpow_inv_natCast_pow ht.le he, pow_succ]
    ring

end MixedLoewner.RamifiedTrace
