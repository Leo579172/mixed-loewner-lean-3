import MixedLoewner.RetainedCutoffWitness
import MixedLoewner.MeasuredCutoffUniqueness
import MixedLoewner.ResidualNormalization

noncomputable section
open Complex Filter Set Polynomial
open scoped Topology
namespace MixedLoewner.RamifiedTrace
open Characteristic
open private input_rows_eq from MixedLoewner.ManuscriptCutoffUniqueness

theorem fitted_cutoff_waves_unique_lowRank {d s e k : ℕ} (hs : s<d) (he : 0<e) (hk : e*(d+s)≤k)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i) {B : ℝ→ℝ} (hB : AnalyticAt ℝ B 0)
    {U : ℂ→ℝ} (hU : AnalyticAt ℝ U 0)
    (φ V ψ W : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0) (hW : ∀ i, AnalyticAt ℝ (W i) 0)
    (shφ : ∀ i x, φ i x=(x^(e:ℝ)⁻¹)^k * V i (x^(e:ℝ)⁻¹))
    (shψ : ∀ i x, ψ i x=(x^(e:ℝ)⁻¹)^k * W i (x^(e:ℝ)⁻¹))
    (inφ : ∀ j<d-s, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (U-kernel v φ) (centerPoint e B t)=0)
    (inψ : ∀ j<d-s, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (U-kernel v ψ) (centerPoint e B t)=0)
    (outφ : ∀ j<s, ∀ᶠ t in 𝓝[>] (0:ℝ), nextPhysical v w φ j e B t=0)
    (outψ : ∀ j<s, ∀ᶠ t in 𝓝[>] (0:ℝ), nextPhysical v w ψ j e B t=0) :
    ∀ i, φ i =ᶠ[𝓝[>] 0] ψ i := by
  apply cutoff_waves_unique_at_rank hs he hk v w hv hw hB φ V ψ W hV hW shφ shψ
  intro j
  by_cases lo : j.val<d-s
  · simp only [physicalRow,if_pos lo]
    filter_upwards [input_rows_eq he v w hB hU φ V hV shφ j (inφ j lo),
      input_rows_eq he v w hB hU ψ W hW shψ j (inψ j lo)] with t h g
    exact h.trans g.symm
  · have top := j.isLt
    filter_upwards [outφ (j.val-(d-s)) (by omega),outψ (j.val-(d-s)) (by omega)] with t h g
    simpa only [physicalRow,if_neg lo,nextPhysical] using h.trans g.symm


end MixedLoewner.RamifiedTrace

namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Characteristic RamifiedTrace PolynomialSites
variable {d R s L : ℕ} {sg : Bool} {v w : Fin d→ℝ} {U : ℂ→ℝ} {D : MeasuredChart}

private theorem chart_at_center {B : ℝ→ℝ} (hB : D.B=centerHeight B D.P.e) (t : ℝ) :
    D.chart (t,0)=centerPoint D.P.e B t := by
  apply Complex.ext <;> simp only [chart,polyChart,centerPoint,hB,centerHeight,add_re,add_im,smul_re,smul_im,
    one_re,one_im,I_re,I_im,smul_eq_mul,mul_zero,mul_one,zero_add,add_zero]

theorem RetainedCutoffFit.identify_waves (fit : RetainedCutoffFit R v w U D s L sg) (hs : s<d) (hsR : s≤R) (depth : D.P.e<D.p)
    (tan : ∀ i≤D.P.e, D.b i=0) (hv : Function.Injective v) (hw : ∀ i, 0<w i) (hU : AnalyticAt ℝ U 0)
    (φ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(D.P.e:ℝ)⁻¹)^(D.P.e*(d+R)) * V i (x^(D.P.e:ℝ)⁻¹))
    (jets : ∀ j<d-s, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (U-kernel v φ) (D.chart (t,0))=0)
    (out : ∀ j<s, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (characteristicY v w (kernel v φ)) (D.chart (t,0))=0) :
    ∀ i, φ i =ᶠ[𝓝[>] 0] fit.waves i := by
  let B := centerTail D.b (D.P.e+1) D.p
  have bh : D.B=centerHeight B D.P.e := realCenter_tangent_factor D.b depth tan
  have pt := chart_at_center bh
  exact fitted_cutoff_waves_unique_lowRank hs D.P.positive (Nat.mul_le_mul_left _ (Nat.add_le_add_left hsR d)) v w hv hw (centerTail_analytic ..) hU φ V fit.waves
    fit.amplitudes hV fit.analytic shape fit.shape (fun j hj=>by simpa only [pt] using jets j hj)
    (fun j hj=>by simpa only [pt] using fit.jets j hj) (fun j hj=>by simpa only [pt,nextPhysical] using out j hj)
    (fun j hj=>by simpa only [pt,nextPhysical] using fit.companionJets j hj)

theorem RetainedCutoffFit.identify_face (fit : RetainedCutoffFit R v w U D s L sg) (depth : D.P.e<D.p)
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
theorem RetainedCutoffWitness.read_face (wit : RetainedCutoffWitness R v w U D L sg)
    (hR : R<d) (hs : s≤L) (hv : Function.Injective v) (hw : ∀ i, 0<w i) (hU : AnalyticAt ℝ U 0)
    (φ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(D.P.e:ℝ)⁻¹)^(D.P.e*(d+R)) * V i (x^(D.P.e:ℝ)⁻¹))
    (jets : ∀ j<d-s, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (U-kernel v φ) (D.chart (t,0))=0)
    (out : ∀ j<s, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (characteristicY v w (kernel v φ)) (D.chart (t,0))=0)
    {m : ℕ} {Q : ℝ[X]} {A : ℝ×ℝ→ℝ} (hq : Q≠0)
    (face : ∀ a : ℝ, AnalyticAt ℝ A (0,a) ∧ A (0,a)=Q.eval a ∧
      Carries D.B D.P.e D.p m a (characteristicY v w (kernel v φ)) A) :
    Q.natDegree≤L ∧ (Q.natDegree=L → posSign Q.leadingCoeff=sg) := by
  obtain ⟨fit⟩ := wit.2.2.2 D .root s hs
  have same := fit.identify_waves (hs.trans_lt (wit.1.trans hR)) (hs.trans wit.1.le) wit.2.1 wit.2.2.1 hv hw hU φ V hV shape jets out
  obtain ⟨_,eq'⟩ := fit.identify_face wit.2.1 wit.2.2.1 same hq face
  exact eq' ▸ ⟨fit.degree,fit.sign⟩

end MixedLoewner.PuiseuxSheets.MeasuredChart
