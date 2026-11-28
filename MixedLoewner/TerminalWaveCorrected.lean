import MixedLoewner.TerminalWaveRankOne
import MixedLoewner.TerminalWaveAllRanks

/-! # Rank-one packets with an inherited characteristic kernel

At a parent site the original field has a carried residual after subtraction
of earlier waves. The old kernel also has a carried companion. Every higher rank
is strictly later on finer centers, including ranks below their derivative domain.
When the two rank-one contributions have the same weight, their signed sum
at that site controls all measured descendants if it is nonzero. -/

noncomputable section
open Complex Filter Set Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Characteristic RamifiedTrace PolynomialSites

/-- Coefficient at rank one, including both terms at equality of weights. -/
def correctedLinearCoefficient {d : ℕ} (hd : 1<d) (e δ h n : ℕ)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i)
    (g q : ℝ) : ℝ :=
  correctedRankCoefficient ⟨1,hd⟩ e δ h n v w hv hw g q

private theorem corrected_decision (D : MeasuredChart) {e p h n d : ℕ}
    (hd : 1<d) (ee : D.P.e=e) (hep : e<p) (hpq : p<D.p)
    (b : ℕ→ℝ) (tan : ∀ j≤e, b j=0) (agree : ∀ j<p, D.b j=b j)
    {a : ℝ} (site : D.b p=a)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i) (sum : ∑ i,w i=1)
    {U : ℂ→ℝ} {u : FormalMultilinearSeries ℝ ℂ ℝ} (hU : HasFPowerSeriesAt U u 0)
    (zero : ∀ l<2*d-1, u l=0) (proj : characteristicH v U =ᶠ[𝓝 0] realInput D.F)
    (φ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(e:ℝ)⁻¹)^(e*(2*d-1))*V i (x^(e:ℝ)⁻¹))
    {G Q : ℝ×ℝ→ℝ} (hG : AnalyticAt ℝ G (0,a)) (hQ : AnalyticAt ℝ Q (0,a))
    (input : Carries (realCenter b p) e p (e*(d-1)+h+d*p) a (U-kernel v φ) G)
    (prev : Carries (realCenter b p) e p (e*(d-1)+(p-e)+n) a (characteristicY v w (kernel v φ)) Q)
    (iso : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput D.F z=0 → characteristicY v w U z≠0)
    (nz : correctedLinearCoefficient hd e (p-e) h n v w hv hw
      (iteratedDeriv (d-2) (fun x=>G (0,x)) a) (deriv (fun x=>Q (0,x)) a) ≠ 0) :
    D.RankOneDecision (characteristicY v w U) (posSign (correctedLinearCoefficient hd e (p-e) h n v w hv hw
      (iteratedDeriv (d-2) (fun x=>G (0,x)) a) (deriv (fun x=>Q (0,x)) a))) := by
  subst e
  let e := D.P.e
  let δ := p-e
  let η := D.p-e
  let old := centerTail b (e+1) p
  let path := centerTail D.b p D.p
  let B := shiftedHeight old path δ
  let L : Fin d := ⟨1,hd⟩
  have hδ : 0<δ := Nat.sub_pos_of_lt hep
  have later : δ<η := by dsimp only [δ,η,e]; omega
  have p0 : e+δ=p := Nat.add_sub_of_le hep.le
  have q0 : e+η=D.p := Nat.add_sub_of_le (hep.trans hpq).le
  have shift : D.B=centerHeight B e := measured_center_translation hep hpq tan agree
  have C0 : realCenter b p=centerHeight old e := realCenter_tangent_factor b hep tan
  have hb := centerTail_analytic b (e+1) p
  have hpath := centerTail_analytic D.b p D.p
  have pa : path 0=a := (centerTail_zero D.b hpq).trans site
  have newCenter (t : ℝ) : D.chart (t,0)=centerPoint e B t := by
    apply Complex.ext <;> simp only [chart,polyChart,centerPoint,shift,centerHeight,add_re,add_im,smul_re,smul_im,
      one_re,one_im,I_re,I_im,smul_eq_mul,mul_zero,mul_one,zero_add,add_zero,e]
  have car : Carries (centerHeight old e) e (e+δ) (e*(d-1)+h+d*(e+δ)) a (U-kernel v φ) G := by
    rw [←C0,p0]; exact input
  have prior : Carries (centerHeight old e) e (e+δ) (e*(d-1)+L.val*δ+n) a (characteristicY v w (kernel v φ)) Q := by
    rw [←C0,p0]; simpa only [L,one_mul] using prev
  let coeff := correctedLinearCoefficient hd e δ h n v w hv hw
    (iteratedDeriv (d-2) (fun x=>G (0,x)) a) (deriv (fun x=>Q (0,x)) a)
  have eq : correctedRankCoefficient L e δ h n v w hv hw
      (iteratedDeriv (d-1-L.val) (fun x=>G (0,x)) a) (iteratedDeriv L.val (fun x=>Q (0,x)) a) = coeff := by
    simp only [coeff,correctedLinearCoefficient,L,iteratedDeriv_one,show d-1-1=d-2 by omega]
  obtain ⟨ψ,W,hW,wshape,jets,faces⟩ := corrected_terminal_companion_face L D.P.positive hδ v w hv hw hb hpath pa
    hU zero φ V hV shape hG hQ car prior (eq ▸ nz)
  obtain ⟨n',P,A,ne,deg,lead,carries⟩ := faces η later
  have sign (dg : P.natDegree=1) : posSign P.leadingCoeff=posSign coeff := by
    rw [lead dg,eq]; simp [L]
  apply D.rankOne_of_fitted_waves (by omega) (hep.trans hpq)
    (fun j hj => (agree j (hj.trans_lt hep)).trans (tan j hj)) v w sum U hU.analyticAt proj _ ψ W _ hW
    wshape _ n' P A ne deg sign _ iso
  · intro j hj
    simpa only [newCenter,B,old,path] using jets j hj
  · intro u
    obtain ⟨reg,val,hcar⟩ := carries u
    refine ⟨reg,val,?_⟩
    rw [shift]
    change Carries (centerHeight B e) e (e+η) n' u (characteristicY v w (kernel v ψ)) A at hcar
    simpa only [q0] using hcar

/-- The actual measured charge on the whole packet satisfies the signed
rank-one cap determined by the issuing site. The old wave companion may
dominate, be dominated, or tie with the normalized residual input. In the
tie case, the hypothesis tests the exact weighted signed sum. -/
theorem corrected_terminal_rankOne_measure (D : MeasuredChart) {p h n d : ℕ}
    (hd : 1<d) (hep : D.P.e<p) (hpq : p<D.p)
    (b : ℕ→ℝ) (tan : ∀ j≤D.P.e, b j=0) (agree : ∀ j<p, D.b j=b j)
    {a : ℝ} (site : D.b p=a)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i) (sum : ∑ i,w i=1)
    {U : ℂ→ℝ} {u : FormalMultilinearSeries ℝ ℂ ℝ} (hU : HasFPowerSeriesAt U u 0)
    (zero : ∀ l<2*d-1, u l=0) (proj : characteristicH v U =ᶠ[𝓝 0] realInput D.F)
    (φ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(D.P.e:ℝ)⁻¹)^(D.P.e*(2*d-1))*V i (x^(D.P.e:ℝ)⁻¹))
    {G Q : ℝ×ℝ→ℝ} (hG : AnalyticAt ℝ G (0,a)) (hQ : AnalyticAt ℝ Q (0,a))
    (input : Carries (realCenter b p) D.P.e p (D.P.e*(d-1)+h+d*p) a (U-kernel v φ) G)
    (prev : Carries (realCenter b p) D.P.e p (D.P.e*(d-1)+(p-D.P.e)+n) a (characteristicY v w (kernel v φ)) Q)
    (iso : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput D.F z=0 → characteristicY v w U z≠0)
    (nz : correctedLinearCoefficient hd D.P.e (p-D.P.e) h n v w hv hw
      (iteratedDeriv (d-2) (fun x=>G (0,x)) a) (deriv (fun x=>Q (0,x)) a) ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, D.measure (characteristicY v w U) t ≤ D.rankOneCap (posSign (correctedLinearCoefficient hd D.P.e (p-D.P.e) h n v w hv hw
      (iteratedDeriv (d-2) (fun x=>G (0,x)) a) (deriv (fun x=>Q (0,x)) a))) := by
  apply D.rankOne_induction
  intro E below _
  obtain ⟨ee,f,le,pfx⟩ := descendant_center_data below
  exact corrected_decision E hd ee hep (hpq.trans_le le) b tan
    (fun j hj => (pfx j (hj.trans hpq)).trans (agree j hj)) ((pfx p hpq).trans site)
    v w hv hw sum hU zero (f ▸ proj) φ V hV shape hG hQ input prev (f ▸ iso) nz

end MixedLoewner.PuiseuxSheets.MeasuredChart
