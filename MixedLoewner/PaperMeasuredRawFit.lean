import MixedLoewner.PaperRawFace
import MixedLoewner.RankOneWaves

/-! # The first comparison for the measured potential and its raw input face -/
noncomputable section
open Complex Polynomial Filter Set Finset
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Characteristic Crossings RamifiedTrace

theorem derivative_iterate_zeroPrimitive (j k : ℕ) (P : ℝ[X]) :
    derivative^[j] (zeroPrimitive^[k+j] P) = zeroPrimitive^[k] P := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show k+j.succ=(k+j).succ by omega,Function.iterate_succ_apply' zeroPrimitive,
      Function.iterate_succ_apply,derivative_zeroPrimitive,ih]

/-- The measured projection fixes the entire polynomial of the actual raw input. -/
theorem raw_input_on_measured_chart (D : MeasuredChart) {d k : ℕ} (hp : D.P.e<D.p)
    (tan : ∀ j≤D.P.e, D.b j=0) (c : Fin d→ℝ)
    (U : ℂ→ℝ) (hU : AnalyticAt ℝ U 0) (proj : characteristicH c U =ᶠ[𝓝 0] realInput D.F)
    (φ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(D.P.e:ℝ)⁻¹)^k*V i (x^(D.P.e:ℝ)⁻¹))
    (jets : ∀ j<d, ∀ᶠ t : ℝ in 𝓝[>] 0, verticalDerivs j (U-kernel c φ) (D.chart (t,0))=0) :
    ∃ G : ℝ×ℝ→ℝ, ∀ a : ℝ, AnalyticAt ℝ G (0,a) ∧
      G (0,a)=((zeroPrimitive^[d]) D.face).eval a ∧
      Carries D.B D.P.e D.p (D.K+d*D.p) a (U-kernel c φ) G := by
  let speed := centerSlope D.b D.p D.P.e
  have cen := D.centerHeight_baseHeight tan
  have dif : ∀ᶠ t in 𝓝 0, HasDerivAt (centerHeight D.baseHeight D.P.e)
      ((D.P.e:ℝ)*t^(D.P.e-1)*speed t) t := by
    rw [cen]; exact Eventually.of_forall (realCenter_deriv _ _ D.P.positive tan)
  have car : Carries D.B D.P.e D.p D.K 0 (characteristicH c U) D.H := by
    filter_upwards [(D.chart_tends 0).eventually proj,(D.profile 0).2.2] with z hp hh ht
    exact hp.trans (hh ht)
  have res := raw_fitted_input_polynomial D.P.positive hp c D.baseHeight_analytic
    (centerSlope_analytic _ _ _) (centerSlope_zero _ _ tan) dif U hU φ V hV shape
    (D.profile 0).1 D.face D.face_ne (Eventually.of_forall fun v=>(D.profile v).2.1)
    (by rwa [cen]) (by simpa only [cen] using jets)
  simpa only [cen] using res

/-- F2 for the actual companion with the normalized scale (h+p)/e and the
actual raw kernel's constant. Both the polynomial and its constant are
chosen before the radius. -/
theorem first_row_of_matched_waves (D : MeasuredChart) {d k m : ℕ}
    (hd : 0<d) (hp : D.P.e<D.p) (tan : ∀ j≤D.P.e, D.b j=0)
    (c w : Fin d→ℝ) (hw : ∑ i,w i=1)
    (U : ℂ→ℝ) (hU : AnalyticAt ℝ U 0) (proj : characteristicH c U =ᶠ[𝓝 0] realInput D.F)
    (φ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(D.P.e:ℝ)⁻¹)^k*V i (x^(D.P.e:ℝ)⁻¹))
    (jets : ∀ j<d, ∀ᶠ t : ℝ in 𝓝[>] 0, verticalDerivs j (U-kernel c φ) (D.chart (t,0))=0)
    {Q : ℝ[X]} {A : ℝ×ℝ→ℝ} (hA : ∀ u : ℝ, AnalyticAt ℝ A (0,u) ∧ A (0,u)=Q.eval u ∧
      Carries D.B D.P.e D.p m u (characteristicY c w (kernel c φ)) A)
    (later : D.K+(D.p-D.P.e)≤m) (tie : D.K+(D.p-D.P.e)=m → Q.natDegree=0) :
    let G := D.firstPaperPrimitive (((D.K+D.p:ℕ):ℝ)/D.P.e) Q (D.K+(D.p-D.P.e)) m
    G.derivative=C (((D.K+D.p:ℕ):ℝ)/D.P.e)*D.face ∧
    G.eval 0=(if D.K+(D.p-D.P.e)=m then Q.eval 0 else 0) ∧
    ∀ᶠ t : ℝ in 𝓝[>] 0, D.measure (characteristicY c w U) t=
      1+∑ a∈G.roots.toFinset,(D.P.childMeasure D.b D.p (characteristicY c w U) t a-1) := by
  obtain ⟨S,fit,hS⟩ := D.fitted_primitive_normalized hd hp tan c w hw U hU proj φ V k hV shape
    jets m A (fun u=>⟨(hA u).1,(hA u).2.2⟩)
  have positive : 0<((D.K+D.p:ℕ):ℝ)/D.P.e :=
    div_pos (by exact_mod_cast (show 0<D.K+D.p by have := D.positive; omega)) (by exact_mod_cast D.P.positive)
  have ker : D.Fits (characteristicY c w (kernel c φ)) A m := fun u=>
    ((hA u).2.2).mono (fun z hh ht _=>hh ht)
  simpa only [sub_add_cancel] using D.measured_first_primitive fit ker Q positive hS
    (fun u=>⟨(hA u).1,(hA u).2.1⟩) later tie

end MixedLoewner.PuiseuxSheets.MeasuredChart
