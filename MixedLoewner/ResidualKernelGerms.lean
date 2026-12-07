import MixedLoewner.ResidualNormalization
import MixedLoewner.RankUniqueness

/-! # Germ identities for the inherited residual and its correction -/
noncomputable section
open Filter Set Complex MixedLoewner.Characteristic MixedLoewner.Interpolation
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace

/-- Subtraction of ordinary waves commutes with every vertical input trace. -/
theorem vertical_kernel_sub {d : ℕ} (v : Fin d → ℝ)
    (φ ψ : Fin d → ℝ → ℝ) (j : ℕ) (z : ℂ)
    (hφ : ∀ i, AnalyticAt ℝ (φ i) (coord (v i) z))
    (hψ : ∀ i, AnalyticAt ℝ (ψ i) (coord (v i) z)) :
    verticalDerivs j (kernel v (fun i x => φ i x-ψ i x)) z =
      verticalDerivs j (kernel v φ) z - verticalDerivs j (kernel v ψ) z := by
  change verticalDerivs j (kernel v (fun i => φ i-ψ i)) z = _
  rw [vertical_kernel v _ j z (fun i => (hφ i).sub (hψ i)),
    vertical_kernel v φ j z hφ,vertical_kernel v ψ j z hψ,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedDeriv_sub (hφ i).contDiffAt (hψ i).contDiffAt]
  ring

/-- Subtraction also commutes with every complementary output trace. -/
theorem vertical_companion_sub {d : ℕ} (v w : Fin d → ℝ) (hv : Function.Injective v)
    (φ ψ : Fin d → ℝ → ℝ) (j : ℕ) (z : ℂ)
    (hφ : ∀ i, AnalyticAt ℝ (φ i) (coord (v i) z))
    (hψ : ∀ i, AnalyticAt ℝ (ψ i) (coord (v i) z)) :
    verticalDerivs j (characteristicY v w (kernel v (fun i x => φ i x-ψ i x))) z =
      verticalDerivs j (characteristicY v w (kernel v φ)) z -
      verticalDerivs j (characteristicY v w (kernel v ψ)) z := by
  change verticalDerivs j (characteristicY v w (kernel v (fun i => φ i-ψ i))) z = _
  rw [vertical_characteristicY_kernel v w hv _ j z (fun i => (hφ i).sub (hψ i)),
    vertical_characteristicY_kernel v w hv φ j z hφ,
    vertical_characteristicY_kernel v w hv ψ j z hψ,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedDeriv_sub (hφ i).contDiffAt (hψ i).contDiffAt]
  ring

/-- Normalized ordinary waves are analytic at every sufficiently small
positive point of an analytic characteristic center. -/
theorem normalized_center_regular {d e k : ℕ} (he : 0 < e)
    (v : Fin d → ℝ) {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (φ V : Fin d → ℝ → ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(e:ℝ)⁻¹)^k*V i (x^(e:ℝ)⁻¹)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, AnalyticAt ℝ (φ i) (coord (v i) (centerPoint e B t)) := by
  apply eventually_all.mpr
  intro i
  have h := (characteristicAbscissa_tendsto hB e he (v i)).eventually
    (ordinary_profile_analytic (hV i) e he k (shape i))
  simpa only [coord_apply,centerPoint,characteristicAbscissa,mul_assoc] using h

private theorem positive_germ_local {f g : ℝ → ℝ} (same : f =ᶠ[𝓝[>] 0] g) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), f =ᶠ[𝓝 x] g := by
  have near := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp same)
  filter_upwards [nhdsWithin_le_nhds near,self_mem_nhdsWithin] with x hx hpos
  filter_upwards [hx,lt_mem_nhds (show 0<x from hpos)] with y hy ypos
  exact hy ypos

/-- Equality of ordinary positive germs identifies all the actual output
jets on an analytic center. -/
theorem companion_center_germ_congr {d e : ℕ} (he : 0 < e)
    (v w : Fin d → ℝ) {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (φ ψ : Fin d → ℝ → ℝ) (same : ∀ i, φ i =ᶠ[𝓝[>] 0] ψ i) (j : ℕ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      verticalDerivs j (characteristicY v w (kernel v φ)) (centerPoint e B t) =
      verticalDerivs j (characteristicY v w (kernel v ψ)) (centerPoint e B t) := by
  have loc (i : Fin d) : ∀ᶠ t in 𝓝[>] (0:ℝ), φ i =ᶠ[𝓝 (coord (v i) (centerPoint e B t))] ψ i := by
    have h := (characteristicAbscissa_tendsto hB e he (v i)).eventually (positive_germ_local (same i))
    simpa only [coord_apply,centerPoint,characteristicAbscissa,mul_assoc] using h
  filter_upwards [eventually_all.mpr loc] with t ht
  have ker : kernel v φ =ᶠ[𝓝 (centerPoint e B t)] kernel v ψ := by
    filter_upwards [eventually_all.mpr fun i => (coord (v i)).continuous.continuousAt.tendsto.eventually (ht i)] with z hz
    simp only [kernel,waves,hz]
  have out : characteristicY v w (kernel v φ) =ᶠ[𝓝 (centerPoint e B t)]
      characteristicY v w (kernel v ψ) := by
    have allLists (L : Fin d → List ℂ) :
        (fun z => ∑ i, w i*directions (L i) (kernel v φ) z) =ᶠ[𝓝 (centerPoint e B t)]
        (fun z => ∑ i, w i*directions (L i) (kernel v ψ) z) := by
      filter_upwards [eventually_all.mpr fun i => directions_congr_germ ker (L i)] with z hz
      simp only [hz]
    exact allLists _
  exact (directions_congr_germ out _).eq_of_nhds

/-- The full complementary field of the ordinary difference is the actual
field difference on each fine chart. -/
theorem companion_chart_sub {d e q k : ℕ} (he : 0<e) (hq : e<q)
    (v w : Fin d → ℝ) (hv : Function.Injective v)
    {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (φ V ψ W : Fin d → ℝ → ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (hW : ∀ i, AnalyticAt ℝ (W i) 0)
    (shφ : ∀ i x, φ i x=(x^(e:ℝ)⁻¹)^k*V i (x^(e:ℝ)⁻¹))
    (shψ : ∀ i x, ψ i x=(x^(e:ℝ)⁻¹)^k*W i (x^(e:ℝ)⁻¹)) (a : ℝ) :
    ∀ᶠ p : ℝ×ℝ in 𝓝 (0,a), 0<p.1 →
      let z := polyChart (centerHeight B e) e q p
      characteristicY v w (kernel v (fun i x => φ i x-ψ i x)) z =
      characteristicY v w (kernel v φ) z-characteristicY v w (kernel v ψ) z := by
  have left (i : Fin d) := fine_abscissa_eventually he hq hB (v i) a
    (ordinary_profile_analytic (hV i) e he k (shφ i))
  have right (i : Fin d) := fine_abscissa_eventually he hq hB (v i) a
    (ordinary_profile_analytic (hW i) e he k (shψ i))
  filter_upwards [eventually_all.mpr left,eventually_all.mpr right] with p hl hr hp
  simpa only [verticalDerivs,List.replicate_zero,directions] using
    vertical_companion_sub v w hv φ ψ 0 _ (fun i => hl i hp) (fun i => hr i hp)

end MixedLoewner.RamifiedTrace
