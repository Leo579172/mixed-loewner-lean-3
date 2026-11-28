import MixedLoewner.ChartM5
import MixedLoewner.CompanionSum
import MixedLoewner.AdmissibleInputRows

/-! # Choosing the raw or absorbed descendant kernel from the effective input -/
open Complex Filter Set MixedLoewner.Characteristic
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- Translate a ramified center by an analytic arc of weight e+δ. -/
def shiftedHeight (b path : ℝ → ℝ) (δ : ℕ) (t : ℝ) := b t+t^(δ-1)*path t

theorem shiftedHeight_analytic {b path : ℝ → ℝ} (hb : AnalyticAt ℝ b 0) (hp : AnalyticAt ℝ path 0)
    (δ : ℕ) : AnalyticAt ℝ (shiftedHeight b path δ) 0 :=
  hb.add ((analyticAt_id.pow _).mul hp)

theorem shiftedHeight_point (e δ : ℕ) (hδ : 0<δ) (b path : ℝ → ℝ) (t : ℝ) :
    centerPoint e (shiftedHeight b path δ) t = polyChart (centerHeight b e) e (e+δ) (t,path t) := by
  apply Complex.ext
  · simp only [centerPoint,polyChart,add_re,smul_re,one_re,I_re,smul_eq_mul,mul_zero,mul_one,add_zero]
  · simp only [centerPoint,polyChart,centerHeight,shiftedHeight,add_im,smul_im,one_im,I_im,smul_eq_mul,mul_zero,mul_one,zero_add,mul_add]
    rw [← mul_assoc,← pow_add,show e+1+(δ-1) = e+δ by omega]

/-- Manufacture the actual wave kernel agreeing with the physical input on
its d−s low input rows, and with zero companion rows through s−1. Taking
s=0 gives the raw kernel, and s=1 gives the first-primitive kernel. -/
theorem matching_kernel {d e s : ℕ} (hs : s<d) (he : 0<e) (v w : Fin d → ℝ)
    (hv : Function.Injective v) (hw : ∀ i, 0<w i) {U : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ}
    (hU : HasFPowerSeriesAt U p 0) (zero : ∀ n<2*d-1, p n=0) {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0) :
    let k := e*(2*d-1)
    ∃ ψ W : Fin d → ℝ → ℝ, (∀ i, AnalyticAt ℝ (W i) 0) ∧
      (∀ i x, ψ i x=(x^(e:ℝ)⁻¹)^k * W i (x^(e:ℝ)⁻¹)) ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ z in 𝓝 (centerPoint e B t), characteristicH v (kernel v ψ) z=0) ∧
      (∀ j<d-s, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (kernel v ψ) (centerPoint e B t)=verticalDerivs j U (centerPoint e B t)) ∧
      (∀ j<s, ∀ᶠ t in 𝓝[>] (0:ℝ), nextPhysical v w ψ j e B t=0) := by
  classical
  let k := e*(2*d-1)
  choose A hA read using fun j : Fin d => admissible_input_rows hU zero hB e he j.val
  let data := fun (j : Fin d) (t : ℝ) => if j.val<d-s then A j t else 0
  have ha (j : Fin d) : AnalyticAt ℝ (data j) 0 := by
    unfold data
    split_ifs
    · exact hA j
    · exact analyticAt_const
  obtain ⟨ψ,W,hW,raw⟩ := physical_mixed_kernel hs he v w hv hw k le_rfl hB data ha
  refine ⟨ψ,W,fun i => (hW i).1,fun i => (hW i).2,raw.mono (fun _ h => h.1),?_,?_⟩
  · intro j hj
    let i : Fin d := ⟨j,by omega⟩
    filter_upwards [raw,nhdsWithin_le_nhds (read i)] with t hk ht
    have row := hk.2 i
    have hl : i.val<d-s := hj
    exact (show verticalDerivs i.val (kernel v ψ) (centerPoint e B t) = _ from by
      simpa only [physicalRow,mixedOrder,if_pos hl,data,k] using row).trans ht.symm
  · intro j hj
    let i : Fin d := ⟨d-s+j,by omega⟩
    have hl : ¬ i.val<d-s := by dsimp [i]; omega
    have val : i.val-(d-s)=j := by dsimp [i]; omega
    filter_upwards [raw] with t hk
    simpa only [nextPhysical,physicalRow,mixedOrder,if_neg hl,data,val,mul_zero] using hk.2 i

/-- All analytic regularity used to differentiate the old kernel and the
fitted remainder on a finer chart follows from their ordinary waves. -/
theorem old_chart_regular {d e q k : ℕ} (he : 0<e) (hq : e<q) (v w : Fin d → ℝ)
    {b : ℝ → ℝ} (hb : AnalyticAt ℝ b 0) (a : ℝ) (φ V : Fin d → ℝ → ℝ)
    (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(e:ℝ)⁻¹)^k * V i (x^(e:ℝ)⁻¹)) {U : ℂ → ℝ} (hU : AnalyticAt ℝ U 0) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,a), 0<p.1 →
      let z := polyChart (centerHeight b e) e q p
      AnalyticAt ℝ U z ∧ AnalyticAt ℝ (kernel v φ) z ∧ AnalyticAt ℝ (U-kernel v φ) z ∧
        AnalyticAt ℝ (characteristicY v w (kernel v φ)) z := by
  let chart := polyChart (centerHeight b e) e q
  have hc : AnalyticAt ℝ chart (0,a) := polyChart_center_analytic hb e q a
  have h0 : chart (0,a)=0 := by simp [chart,polyChart,centerHeight,zero_pow he.ne',zero_pow (by omega : q≠0)]
  have san := eventually_all.mpr fun i => fine_abscissa_eventually he hq hb (v i) a
    (ordinary_profile_analytic (hV i) e he k (shape i))
  filter_upwards [san,(h0 ▸ hc.continuousAt.tendsto).eventually hU.eventually_analyticAt] with p h han ht
  have ker : AnalyticAt ℝ (kernel v φ) (chart p) := by
    unfold kernel waves
    apply Finset.analyticAt_sum
    intro i _
    exact analyticAt_const.mul ((h i ht).comp ((coord (v i)).analyticAt _))
  refine ⟨han,ker,han.sub ker,?_⟩
  unfold characteristicY
  apply Finset.analyticAt_sum
  intro i _
  exact analyticAt_const.mul (directions_analyticAt ker _)

end
end MixedLoewner.RamifiedTrace
