import MixedLoewner.TerminalWaveAllRanks
import MixedLoewner.MeasuredTerminalCenter
import MixedLoewner.RankOneWaves

/-! # The all-rank first comparison from physical parent data -/

noncomputable section
open Complex Filter Set Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Characteristic RamifiedTrace PolynomialSites

/-- Over a noncancelling parent rank, physical waves give the first comparison
on every measured finer chart. The conclusion allows the exact primitive row
when the primitive dominates or ties with a constant kernel. -/
theorem terminal_first_comparison (D : MeasuredChart) {p h n d : ℕ} (L : Fin d) (hep : D.P.e<p)
    (hpq : p<D.p) (b : ℕ→ℝ) (tan : ∀ j≤D.P.e, b j=0) (agree : ∀ j<p, D.b j=b j)
    {a : ℝ} (site : D.b p=a) (v w : Fin d→ℝ) (hv : Function.Injective v)
    (hw : ∀ i, 0<w i) (sum : ∑ i,w i=1)
    {U : ℂ→ℝ} {u : FormalMultilinearSeries ℝ ℂ ℝ} (hU : HasFPowerSeriesAt U u 0)
    (zero : ∀ l<2*d-1, u l=0) (proj : characteristicH v U =ᶠ[𝓝 0] realInput D.F)
    (φ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(D.P.e:ℝ)⁻¹)^(D.P.e*(2*d-1))*V i (x^(D.P.e:ℝ)⁻¹))
    {G Q : ℝ×ℝ→ℝ} (hG : AnalyticAt ℝ G (0,a)) (hQ : AnalyticAt ℝ Q (0,a))
    (input : Carries (realCenter b p) D.P.e p (D.P.e*(d-1)+h+d*p) a (U-kernel v φ) G)
    (prev : Carries (realCenter b p) D.P.e p (D.P.e*(d-1)+L.val*(p-D.P.e)+n) a
      (characteristicY v w (kernel v φ)) Q)
    (iso : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput D.F z=0 → characteristicY v w U z≠0) :
    let coeff := correctedRankCoefficient L D.P.e (p-D.P.e) h n v w hv hw
      (iteratedDeriv (d-1-L.val) (fun x=>G (0,x)) a) (iteratedDeriv L.val (fun x=>Q (0,x)) a)
    coeff≠0 → ∀ assigned : SignedInduction.Assigned, ∀ᶠ t : ℝ in 𝓝[>] 0,
      D.FirstAlternative assigned L.val (posSign coeff) (characteristicY v w U) t := by
  intro c nz assigned
  let e := D.P.e
  let δ := p-e
  let η := D.p-e
  let old := centerTail b (e+1) p
  let path := centerTail D.b p D.p
  let B := shiftedHeight old path δ
  have hδ : 0<δ := Nat.sub_pos_of_lt hep
  have later : δ<η := by dsimp only [δ,η,e]; omega
  have p0 : e+δ=p := Nat.add_sub_of_le hep.le
  have q0 : e+η=D.p := Nat.add_sub_of_le (hep.trans hpq).le
  have shift : D.B=centerHeight B e := measured_center_translation hep hpq tan agree
  have C0 : realCenter b p=centerHeight old e := realCenter_tangent_factor b hep tan
  have center (t : ℝ) : D.chart (t,0)=centerPoint e B t := by
    apply Complex.ext <;> simp only [chart,polyChart,centerPoint,shift,centerHeight,add_re,add_im,smul_re,smul_im,
      one_re,one_im,I_re,I_im,smul_eq_mul,mul_zero,mul_one,zero_add,add_zero,e]
  have car : Carries (centerHeight old e) e (e+δ) (e*(d-1)+h+d*(e+δ)) a (U-kernel v φ) G := by
    rw [←C0,p0]; exact input
  have prior : Carries (centerHeight old e) e (e+δ) (e*(d-1)+L.val*δ+n) a (characteristicY v w (kernel v φ)) Q := by
    rw [←C0,p0]; exact prev
  obtain ⟨ψ,W,hW,wshape,jets,faces⟩ := corrected_terminal_companion_face L D.P.positive hδ v w hv hw
    (centerTail_analytic b (e+1) p) (centerTail_analytic D.b p D.p)
    ((centerTail_zero D.b hpq).trans site) hU zero φ V hV shape hG hQ car prior nz
  obtain ⟨m,P,A,ne,deg,lead,carries⟩ := faces η later
  have hA (u : ℝ) : AnalyticAt ℝ A (0,u) ∧ A (0,u)=P.eval u ∧
      Carries D.B e D.p m u (characteristicY v w (kernel v ψ)) A := by
    obtain ⟨reg,val,ca⟩ := carries u
    refine ⟨reg,val,?_⟩
    rw [shift]
    change Carries (centerHeight B e) e (e+η) m u (characteristicY v w (kernel v ψ)) A at ca
    simpa only [q0] using ca
  have sgn (eq : P.natDegree=L.val) : posSign P.leadingCoeff=posSign c := by
    rw [lead eq]
    have fac : (0:ℝ)<L.val.factorial := by exact_mod_cast Nat.factorial_pos _
    simp only [posSign,div_pos_iff_of_pos_right fac,c,δ,e]
  obtain ⟨S,α,pos,raw,profile⟩ := D.fitted_primitive (by have := L.isLt; omega) (hep.trans hpq)
    (fun j hj => (agree j (hj.trans_lt hep)).trans (tan j hj)) v w sum U hU.analyticAt proj ψ W _ hW wshape
    (fun j hj => by simpa only [center] using jets j hj) m A (fun u => ⟨(hA u).1,(hA u).2.2⟩)
  let Y := characteristicY v w U
  let K := characteristicY v w (kernel v ψ)
  have hk : D.Fits K A m := fun u => ((hA u).2.2).mono (fun _ hz ht _ => hz ht)
  have hi : ∀ᶠ x : ℂ in 𝓝 0, x≠0 → realInput D.F x=0 → (Y x-K x)+K x≠0 := by simpa only [sub_add_cancel] using iso
  simpa only [K,sub_add_cancel] using D.first_weight_comparison assigned L.val (posSign c) raw hk P ne pos
    profile (fun u => ⟨(hA u).1,(hA u).2.1⟩) deg sgn hi

end MixedLoewner.PuiseuxSheets.MeasuredChart
