import MixedLoewner.RamifiedProfile
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Reconstructing the characteristic wave in the ordinary positive coordinate -/
noncomputable section
open Filter
open scoped Topology
namespace MixedLoewner.RamifiedTrace

theorem exists_ordinary_wave {B U : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (hU : AnalyticAt ℝ U 0) (e : ℕ) (he : e ≠ 0) (c : ℝ) (k : ℕ) :
    ∃ V φ : ℝ → ℝ, AnalyticAt ℝ V 0 ∧ V 0 = U 0 ∧
      (∀ x, φ x = (x^(e : ℝ)⁻¹)^k * V (x^(e : ℝ)⁻¹)) ∧
      (∀ᶠ x in 𝓝[>] 0, AnalyticAt ℝ φ x) ∧
      ∀ᶠ t in 𝓝[>] 0, φ (t^e+c*t^(e+1)*B t) = t^k*U t := by
  obtain ⟨V,hV,hV0,htrace⟩ := exists_characteristic_profile hB hU e he c k
  let d := (e:ℝ)⁻¹
  have hD : 0 < d := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero he))
  let R (x : ℝ) := x^d
  let φ (x : ℝ) := (R x)^k * V (R x)
  have hR : Tendsto R (𝓝 0) (𝓝 0) := by
    simpa [R, Real.zero_rpow hD.ne'] using ((Real.continuous_rpow_const hD.le).continuousAt (x := 0)).tendsto
  refine ⟨V,φ,hV,hV0,fun _ => rfl,?_,?_⟩
  · filter_upwards [(hR.eventually hV.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with x hx hx0
    have hpos : 0 < x := hx0
    have hlog : AnalyticAt ℝ (fun v : ℝ => Real.exp (Real.log v*d)) x :=
      analyticAt_rexp.comp ((analyticAt_log hpos).mul analyticAt_const)
    have hra : AnalyticAt ℝ R x := hlog.congr ((lt_mem_nhds hpos).mono
      (fun _ hy => (Real.rpow_def_of_pos hy d).symm))
    exact (hra.pow k).mul (hx.comp hra)
  · obtain ⟨_,_,_,_,_,_,heq⟩ := exists_characteristicCoordinate_inverse hB e he c
    have hbase : ContinuousAt (fun t : ℝ => 1+c*t*B t) 0 := by fun_prop (disch := exact hB.continuousAt)
    have hpos := hbase.eventually (lt_mem_nhds (by simp : 0 < 1+c*0*B 0))
    filter_upwards [heq.filter_mono nhdsWithin_le_nhds, hpos.filter_mono nhdsWithin_le_nhds,
      htrace.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hUpos hw htpos
    have hf : 0 < characteristicCoordinate e c B t :=
      mul_pos (show 0 < t from htpos) (Real.rpow_pos_of_pos hUpos _)
    simpa only [φ,R,d,← ht,Real.pow_rpow_inv_natCast hf.le he] using hw

end MixedLoewner.RamifiedTrace
