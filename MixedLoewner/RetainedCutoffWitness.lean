import MixedLoewner.TerminalCutoffWitness
import MixedLoewner.LowRankFieldFace

/-! # Cutoff assignments at the effective normalization

The normalization is `d+R`, where `R` is the residual rank. The assignment
is asserted only for strictly smaller retained ranks. Its fits are actual
physical kernels with the exact input and companion trace equations.
-/
noncomputable section
open Complex Filter Set Polynomial
open scoped Topology
namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Characteristic RamifiedTrace PolynomialSites

structure RetainedCutoffFit {d : ℕ} (R : ℕ) (v w : Fin d → ℝ) (U : ℂ → ℝ) (D : MeasuredChart)
    (s L : ℕ) (sg : Bool) where
  waves : Fin d → ℝ → ℝ
  amplitudes : Fin d → ℝ → ℝ
  analytic : ∀ i, AnalyticAt ℝ (amplitudes i) 0
  shape : ∀ i x, waves i x=(x^(D.P.e:ℝ)⁻¹)^(D.P.e*(d+R))*amplitudes i (x^(D.P.e:ℝ)⁻¹)
  jets : ∀ j < d-s, ∀ᶠ t : ℝ in 𝓝[>] 0, verticalDerivs j (U-kernel v waves) (D.chart (t,0)) = 0
  companionJets : ∀ j < s, ∀ᶠ t : ℝ in 𝓝[>] 0,
    verticalDerivs j (characteristicY v w (kernel v waves)) (D.chart (t,0)) = 0
  weight : ℕ
  polynomial : ℝ[X]
  profile : ℝ × ℝ → ℝ
  nonzero : polynomial ≠ 0
  degree : polynomial.natDegree ≤ L
  sign : polynomial.natDegree = L → posSign polynomial.leadingCoeff = sg
  measured : ∀ a : ℝ, AnalyticAt ℝ profile (0,a) ∧ profile (0,a)=polynomial.eval a ∧
    Carries D.B D.P.e D.p weight a (characteristicY v w (kernel v waves)) profile

/-- A physical assignment fixes the sign and bounds the companion degree
at every allowed cutoff on every finer center over its issuing site. -/
def RetainedCutoffWitness {d : ℕ} (R : ℕ) (v w : Fin d → ℝ) (U : ℂ → ℝ) (D : MeasuredChart)
    (L : ℕ) (sg : Bool) : Prop :=
  L < R ∧ D.P.e < D.p ∧ (∀ j ≤ D.P.e, D.b j = 0) ∧
    ∀ E : MeasuredChart, D.Descendant E → ∀ s : ℕ, s ≤ L → Nonempty (RetainedCutoffFit R v w U E s L sg)

theorem RetainedCutoffWitness.descend {d R : ℕ} {v w : Fin d → ℝ} {U : ℂ → ℝ}
    {D E : MeasuredChart} {L : ℕ} {sg : Bool} (h : RetainedCutoffWitness R v w U D L sg)
    (path : D.Descendant E) : RetainedCutoffWitness R v w U E L sg := by
  obtain ⟨ee,_,le,pfx⟩ := descendant_center_data path
  refine ⟨h.1,ee ▸ h.2.1.trans_le le,?_,fun H step => h.2.2.2 H (path.trans step)⟩
  intro j hj
  have ge := ee ▸ hj
  exact (pfx j (lt_of_le_of_lt ge h.2.1)).trans (h.2.2.1 j ge)

theorem retained_from_translated_fit {d R s L : ℕ} {v w : Fin d → ℝ} {U : ℂ → ℝ}
    (D : MeasuredChart) {B : ℝ → ℝ} (shift : D.B = centerHeight B D.P.e)
    {η : ℕ} (size : D.P.e + η = D.p) (sg : Bool)
    (ψ V : Fin d → ℝ → ℝ) (reg : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, ψ i x=(x^(D.P.e:ℝ)⁻¹)^(D.P.e*(d+R))*V i (x^(D.P.e:ℝ)⁻¹))
    (jets : ∀ j < d-s, ∀ᶠ t : ℝ in 𝓝[>] 0, verticalDerivs j (U-kernel v ψ) (centerPoint D.P.e B t) = 0)
    (out : ∀ j < s, ∀ᶠ t : ℝ in 𝓝[>] 0, nextPhysical v w ψ j D.P.e B t = 0)
    (m : ℕ) (P : ℝ[X]) (A : ℝ × ℝ → ℝ) (nz : P ≠ 0) (deg : P.natDegree ≤ L)
    (lead : P.natDegree=L → posSign P.leadingCoeff=sg)
    (profile : ∀ a : ℝ, AnalyticAt ℝ A (0,a) ∧ A (0,a)=P.eval a ∧
      Carries (centerHeight B D.P.e) D.P.e (D.P.e+η) m a (characteristicY v w (kernel v ψ)) A) :
    Nonempty (RetainedCutoffFit R v w U D s L sg) := by
  have center (t : ℝ) : D.chart (t,0)=centerPoint D.P.e B t := by
    apply Complex.ext <;> simp only [chart,polyChart,centerPoint,shift,centerHeight,add_re,add_im,smul_re,smul_im,
      one_re,one_im,I_re,I_im,smul_eq_mul,mul_zero,mul_one,zero_add,add_zero]
  exact ⟨⟨ψ,V,reg,shape,fun j hj => by simpa only [center] using jets j hj,
    fun j hj => by simpa only [center,nextPhysical] using out j hj,m,P,A,nz,deg,lead,
    fun a => by simpa only [shift,size] using profile a⟩⟩


end MixedLoewner.PuiseuxSheets.MeasuredChart
