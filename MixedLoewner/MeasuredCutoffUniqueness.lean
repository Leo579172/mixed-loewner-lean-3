import MixedLoewner.ManuscriptCutoffUniqueness
import MixedLoewner.TerminalCutoffWitness

/-! # Transferring a hereditary assignment to an independently computed cutoff

On an actual measured chart the assigned fit determines the physical wave
germ at every cutoff. Its assigned sign and degree consequently apply to an
independently computed nonzero angular polynomial at that cutoff.
-/
noncomputable section
open Complex Filter Set Polynomial
open scoped Topology
namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Characteristic RamifiedTrace PolynomialSites
variable {d s L : ℕ} {sg : Bool} {v w : Fin d→ℝ} {U : ℂ→ℝ} {D : MeasuredChart}

private theorem chart_at_center {B : ℝ→ℝ} (hB : D.B=centerHeight B D.P.e) (t : ℝ) :
    D.chart (t,0)=centerPoint D.P.e B t := by
  apply Complex.ext <;> simp only [chart,polyChart,centerPoint,hB,centerHeight,add_re,add_im,smul_re,smul_im,
    one_re,one_im,I_re,I_im,smul_eq_mul,mul_zero,mul_one,zero_add,add_zero]

theorem CutoffFit.identify_waves (fit : CutoffFit v w U D s L sg) (hs : s<d) (depth : D.P.e<D.p)
    (tan : ∀ i≤D.P.e, D.b i=0) (hv : Function.Injective v) (hw : ∀ i, 0<w i) (hU : AnalyticAt ℝ U 0)
    (φ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(D.P.e:ℝ)⁻¹)^(D.P.e*(2*d-1)) * V i (x^(D.P.e:ℝ)⁻¹))
    (jets : ∀ j<d-s, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (U-kernel v φ) (D.chart (t,0))=0)
    (out : ∀ j<s, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (characteristicY v w (kernel v φ)) (D.chart (t,0))=0) :
    ∀ i, φ i =ᶠ[𝓝[>] 0] fit.waves i := by
  let B := centerTail D.b (D.P.e+1) D.p
  have bh : D.B=centerHeight B D.P.e := realCenter_tangent_factor D.b depth tan
  have pt := chart_at_center bh
  exact fitted_cutoff_waves_unique hs D.P.positive le_rfl v w hv hw (centerTail_analytic ..) hU φ V fit.waves
    fit.amplitudes hV fit.analytic shape fit.shape (fun j hj=>by simpa only [pt] using jets j hj)
    (fun j hj=>by simpa only [pt] using fit.jets j hj) (fun j hj=>by simpa only [pt,nextPhysical] using out j hj)
    (fun j hj=>by simpa only [pt,nextPhysical] using fit.companionJets j hj)

theorem CutoffFit.identify_face (fit : CutoffFit v w U D s L sg) (depth : D.P.e<D.p)
    (tan : ∀ i≤D.P.e, D.b i=0) {φ : Fin d→ℝ→ℝ}
    (waves : ∀ i, φ i =ᶠ[𝓝[>] 0] fit.waves i) {m : ℕ} {Q : ℝ[X]} {A : ℝ×ℝ→ℝ} (hq : Q≠0)
    (face : ∀ a : ℝ, AnalyticAt ℝ A (0,a) ∧ A (0,a)=Q.eval a ∧
      Carries D.B D.P.e D.p m a (characteristicY v w (kernel v φ)) A) :
    m=fit.weight ∧ Q=fit.polynomial := by
  have bh := realCenter_tangent_factor D.b depth tan
  apply angular_faces_unique hq fit.nonzero face fit.measured
  intro a
  rw [show D.B=_ from bh]
  exact companion_chart_congr D.P.positive depth v w (centerTail_analytic ..) φ fit.waves waves a

/-- A hereditary witness is read on any actual cutoff family. The bounds and
equality-case sign are transferred by equality of the full face polynomial. -/
theorem PhysicalCutoffWitness.read_face (wit : PhysicalCutoffWitness v w U D L sg)
    (hs : s≤L) (hv : Function.Injective v) (hw : ∀ i, 0<w i) (hU : AnalyticAt ℝ U 0)
    (φ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(D.P.e:ℝ)⁻¹)^(D.P.e*(2*d-1)) * V i (x^(D.P.e:ℝ)⁻¹))
    (jets : ∀ j<d-s, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (U-kernel v φ) (D.chart (t,0))=0)
    (out : ∀ j<s, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (characteristicY v w (kernel v φ)) (D.chart (t,0))=0)
    {m : ℕ} {Q : ℝ[X]} {A : ℝ×ℝ→ℝ} (hq : Q≠0)
    (face : ∀ a : ℝ, AnalyticAt ℝ A (0,a) ∧ A (0,a)=Q.eval a ∧
      Carries D.B D.P.e D.p m a (characteristicY v w (kernel v φ)) A) :
    Q.natDegree≤L ∧ (Q.natDegree=L → posSign Q.leadingCoeff=sg) := by
  obtain ⟨fit⟩ := wit.2.2.2 D .root s hs
  have same := fit.identify_waves (hs.trans_lt wit.1) wit.2.1 wit.2.2.1 hv hw hU φ V hV shape jets out
  obtain ⟨_,eq'⟩ := fit.identify_face wit.2.1 wit.2.2.1 same hq face
  exact eq' ▸ ⟨fit.degree,fit.sign⟩

end MixedLoewner.PuiseuxSheets.MeasuredChart
