import MixedLoewner.DescendantRaw

/-! # Signed M5 rank on the actual descendant raw or first-primitive fit -/
open Complex Filter Set MixedLoewner.Characteristic
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- From a normalized analytic input and the two carried profiles on the
issuing chart, construct the actual descendant fit at cutoff s and compute
its rank-r physical mode (s≤r). Its boundary coefficient is fixed by the
parent profiles, including in a tie. No descendant fit, measured trace
data, rank solution, positivity witness or fine angular chart is assumed. -/
theorem raw_chart_m5 {d L r s e δ h n : ℕ} (dim : L+r+1=d) (hs : s≤r) (he : 0<e) (hδ : 0<δ)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i)
    {U : ℂ → ℝ} {p : FormalMultilinearSeries ℝ ℂ ℝ} (hU : HasFPowerSeriesAt U p 0) (zero : ∀ l<2*d-1, p l=0)
    {a : ℝ} {b path : ℝ → ℝ} (hb : AnalyticAt ℝ b 0) (hp : AnalyticAt ℝ path 0) (p0 : path 0=a)
    (φ V : Fin d → ℝ → ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(e:ℝ)⁻¹)^(e*(2*d-1))*V i (x^(e:ℝ)⁻¹))
    {G Q : ℝ × ℝ → ℝ} (hG : AnalyticAt ℝ G (0,a)) (hQ : AnalyticAt ℝ Q (0,a))
    (input : Carries (centerHeight b e) e (e+δ) (e*(d-1)+h+d*(e+δ)) a (U-kernel v φ) G)
    (old : Carries (centerHeight b e) e (e+δ) (e*(d-1)+r*δ+n) a (characteristicY v w (kernel v φ)) Q) :
    let k := e*(2*d-1)
    let B := shiftedHeight b path δ
    let m := h+(r+1)*δ
    ∃ (ψ : Fin d → ℝ → ℝ) (C : ℝ), 0<C ∧
      (∀ heig : ((2*d-1:ℕ):ℝ) ≤ (k:ℝ)/e+(m:ℝ)/e, C=inputMultiplier dim v w hv hw ((k:ℝ)/e+(m:ℝ)/e) heig) ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ z in 𝓝 (centerPoint e B t), characteristicH v (kernel v ψ) z=0) ∧
      (∀ j<d-s, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (kernel v ψ) (centerPoint e B t)=verticalDerivs j U (centerPoint e B t)) ∧
      (∀ j<s, ∀ᶠ t in 𝓝[>] (0:ℝ), nextPhysical v w ψ j e B t=0) ∧
      CarriesRank v w ψ ⟨r,by omega⟩ e k (min m n) B
        ((if m≤n then C*iteratedDeriv L (fun x => G (0,x)) a else 0) +
         (if n≤m then iteratedDeriv r (fun x => Q (0,x)) a else 0)) := by
  let B := shiftedHeight b path δ
  have hB : AnalyticAt ℝ B 0 := shiftedHeight_analytic hb hp δ
  have center (t) : centerPoint e B t = polyChart (centerHeight b e) e (e+δ) (t,path t) :=
    shiftedHeight_point e δ hδ b path t
  obtain ⟨ψ,W,hW,ψshape,kernelEq,inputs,outputs⟩ := matching_kernel (s:=s) (by omega) he v w hv hw hU zero hB
  have reg := old_chart_regular he (by omega : e<e+δ) v w hb a φ V hV shape hU.analyticAt
  have cont : ContinuousAt (fun t => (t,path t)) 0 := continuousAt_id.prodMk hp.continuousAt
  have regLine : ∀ᶠ t in 𝓝[>] (0:ℝ), AnalyticAt ℝ U (centerPoint e B t) ∧
      AnalyticAt ℝ (kernel v φ) (centerPoint e B t) := by
    have ht : Tendsto (fun t => (t,path t)) (𝓝 0) (𝓝 (0,a)) := by simpa only [p0] using cont.tendsto
    filter_upwards [nhdsWithin_le_nhds (ht.eventually reg),self_mem_nhdsWithin] with t hr hpos
    exact center t ▸ ⟨(hr hpos).1,(hr hpos).2.1⟩
  have fit (j : ℕ) (hj : j≤L) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      verticalDerivs j (kernel v ψ) (centerPoint e B t)-verticalDerivs j (kernel v φ) (centerPoint e B t) =
      verticalDerivs j (U-kernel v φ) (centerPoint e B t) := by
    filter_upwards [inputs j (by omega),regLine] with t match' han
    rw [match']
    exact (directions_sub_analytic han.1 han.2 _).symm
  obtain ⟨_,T,C,_,hC,c0,mode,_⟩ := m5_from_parent_charts dim he hδ v w hv hw hB hp p0 (Eventually.of_forall center)
    φ ψ V W hV hW shape ψshape hG hQ input old
    (reg.mono (fun _ hr h => (hr h).2.2.1)) (reg.mono (fun _ hr h => (hr h).2.2.2)) fit
  rw [c0] at mode
  exact ⟨ψ,C,hC.1,hC.2,kernelEq,inputs,outputs,mode⟩

end
end MixedLoewner.RamifiedTrace
