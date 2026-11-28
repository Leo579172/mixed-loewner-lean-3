import MixedLoewner.GeometricRay
import MixedLoewner.CartesianExtension

/-! # Constructing a joint sheet system from the real input and its derivative -/
noncomputable section
open Complex Filter
open scoped Topology
namespace MixedLoewner.PuiseuxSheets

private theorem real_extension {u : ℂ → ℝ} (hu : AnalyticAt ℝ u 0)
    (hr : ¬∀ᶠ y : ℝ in 𝓝 0, u ⟨0,y⟩ = 0) :
    ∃ F : ℂ × ℂ → ℂ, AnalyticAt ℂ F (0,0) ∧ (¬∀ᶠ y : ℂ in 𝓝 0, F (0,y) = 0) ∧
      (∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), (F (embedPair z)).im=0) ∧ realInput F =ᶠ[𝓝 0] u := by
  obtain ⟨F,hF,hex⟩ := Analytic.exists_cartesian_holomorphic_extension ((ofRealCLM.analyticAt _).comp hu)
  change ∀ᶠ z : ℂ in 𝓝 0, F ((z.re:ℂ),(z.im:ℂ))=(u z:ℂ) at hex
  have hplane : Tendsto (fun z : ℝ × ℝ => (z.1:ℂ)+z.2*I) (𝓝 (0,0)) (𝓝 0) := by
    have hc : Continuous (fun z : ℝ × ℝ => (z.1:ℂ)+z.2*I) := by fun_prop
    simpa using (hc.continuousAt (x := (0,0))).tendsto
  have hvert : Tendsto (fun y : ℝ => (y:ℂ)*I) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_ofReal.mul continuous_const).continuousAt.tendsto (x := (0:ℝ))
  refine ⟨F,hF,?_,?_,?_⟩
  · intro hz
    apply hr
    have hC : Tendsto (fun y : ℝ => (y:ℂ)) (𝓝 0) (𝓝 0) := by simpa using (continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto
    filter_upwards [hC.eventually hz,hvert.eventually hex] with y h1 h2
    have he : (y:ℂ)*I = ⟨0,y⟩ := by apply Complex.ext <;> simp
    rw [he] at h2
    change F (0,(y:ℂ)) = (u ⟨0,y⟩:ℂ) at h2
    exact_mod_cast h2.symm.trans h1
  · filter_upwards [hplane.eventually hex] with z hz
    simpa [embedPair] using congrArg Complex.im hz
  · exact hex.mono fun z hz => congrArg Complex.re hz

/-- One common ramification and actual units for u and all derivatives
in the requested transverse characteristic product. -/
theorem exists_germPair {u : ℂ → ℝ} (hu : AnalyticAt ℝ u 0) (cs : List ℝ)
    (hreg : ¬∀ᶠ y : ℝ in 𝓝 0, u ⟨0,y⟩=0)
    (hregH : ¬∀ᶠ y : ℝ in 𝓝 0,
      Characteristic.directions (cs.map Characteristic.transDirection) u ⟨0,y⟩ = 0) :
    ∃ A : GermPair, A.cs=cs ∧ realInput A.input =ᶠ[𝓝 0] u ∧
      realInput A.output =ᶠ[𝓝 0] Characteristic.directions (cs.map Characteristic.transDirection) u := by
  obtain ⟨F,hF,hrF,hRF,heF⟩ := real_extension hu hreg
  obtain ⟨H,hH,hrH,hRH,heH⟩ := real_extension (Characteristic.directions_analyticAt hu _) hregH
  obtain ⟨P,Q,hPQ⟩ := common_germ_preparations hF hH hrF hrH
  refine ⟨⟨F,H,P,Q,hPQ,hF,hH,hRF,hRH,cs,?_⟩,rfl,heF,heH⟩
  exact (Characteristic.directions_congr_germ heF _).trans heH.symm

end MixedLoewner.PuiseuxSheets
