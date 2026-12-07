import MixedLoewner.RetainedCutoffWitness
import MixedLoewner.LowRankTerminalCompanion

/-! # Issuing a retained rank on an already fitted subtree

The actual inherited fits are reused and their companion faces are rebuilt
using both M5 columns and the strictly later residual. No Taylor-series
assumption on the input is added to the incoming assignment.
-/
noncomputable section
open Complex Filter Set Polynomial
open scoped Topology
namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Characteristic RamifiedTrace PolynomialSites

theorem retainedCutoffWitness_of_corrected_on_assignment (D : MeasuredChart) {p h n d R : ℕ} (hR : R<d) (L : Fin d) (hLR : L.val<R)
    (hep : D.P.e<p) (hpq : p<D.p) (b : ℕ→ℝ) (tan : ∀ j≤D.P.e, b j=0) (agree : ∀ j<p, D.b j=b j)
    {a : ℝ} (site : D.b p=a) (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i)
    {U : ℂ→ℝ} (hU : AnalyticAt ℝ U 0)
    {K : ℕ} {sg : Bool} (old : RetainedCutoffWitness R v w U D K sg) (lower : L.val ≤ K)
    (φ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(D.P.e:ℝ)⁻¹)^(D.P.e*(d+R))*V i (x^(D.P.e:ℝ)⁻¹))
    {G Q : ℝ×ℝ→ℝ} (hG : AnalyticAt ℝ G (0,a)) (hQ : AnalyticAt ℝ Q (0,a))
    (input : Carries (realCenter b p) D.P.e p (D.P.e*R+h+d*p) a (U-kernel v φ) G)
    (prev : Carries (realCenter b p) D.P.e p (D.P.e*R+L.val*(p-D.P.e)+n) a
      (characteristicY v w (kernel v φ)) Q) :
    let c := correctedRankCoefficient_lowRank R L hLR.le D.P.e (p-D.P.e) h n v w hv hw
      (iteratedDeriv (d-1-L.val) (fun x=>G (0,x)) a) (iteratedDeriv L.val (fun x=>Q (0,x)) a)
    c≠0 → RetainedCutoffWitness R v w U D L.val (posSign c) := by
  dsimp only
  intro nz
  refine ⟨hLR,hep.trans hpq,fun j hj => (agree j (hj.trans_lt hep)).trans (tan j hj),?_⟩
  intro E path s hs
  obtain ⟨ee,_,le,pfx⟩ := descendant_center_data path
  let e := E.P.e
  have ep : e < p := by simpa only [e,ee] using hep
  have pq := hpq.trans_le le
  let parentCenter := centerTail b (e+1) p
  let arc := centerTail E.b p E.p
  have tan' : ∀ j ≤ e, b j = 0 := by simpa only [e,ee] using tan
  have pref (j) (hj : j < p) := (pfx j (hj.trans hpq)).trans (agree j hj)
  have shift : E.B=centerHeight (shiftedHeight parentCenter arc (p-e)) e := measured_center_translation ep pq tan' pref
  have car : Carries (centerHeight parentCenter e) e (e+(p-e)) (e*R+h+d*(e+(p-e))) a (U-kernel v φ) G := by
    rw [←realCenter_tangent_factor b ep tan',Nat.add_sub_of_le ep.le]
    simpa only [e,ee] using input
  have prior : Carries (centerHeight parentCenter e) e (e+(p-e)) (e*R+L.val*(p-e)+n) a
      (characteristicY v w (kernel v φ)) Q := by
    rw [←realCenter_tangent_factor b ep tan',Nat.add_sub_of_le ep.le]
    simpa only [e,ee] using prev
  obtain ⟨fit⟩ := old.2.2.2 E path s (hs.trans lower)
  let B := shiftedHeight (centerTail b (e+1) p) (centerTail E.b p E.p) (p-e)
  have hB := shiftedHeight_analytic (centerTail_analytic b (e+1) p)
    (centerTail_analytic E.b p E.p) (p-e)
  have center (t : ℝ) : E.chart (t,0)=centerPoint e B t := by
    apply Complex.ext <;> simp only [chart,polyChart,centerPoint,shift,centerHeight,add_re,add_im,smul_re,smul_im,
      one_re,one_im,I_re,I_im,smul_eq_mul,mul_zero,mul_one,zero_add,add_zero,B,parentCenter,arc,e]
  have jets (j) (hj : j < d-s) : ∀ᶠ t : ℝ in 𝓝[>] 0,
      verticalDerivs j (U-kernel v fit.waves) (centerPoint e B t)=0 := by
    simpa only [center] using fit.jets j hj
  have outputs (j) (hj : j<s) : ∀ᶠ t : ℝ in 𝓝[>] 0, nextPhysical v w fit.waves j e B t=0 := by
    simpa only [nextPhysical,center] using fit.companionJets j hj
  have rows (j) (hj : j<d-s) : ∀ᶠ t : ℝ in 𝓝[>] 0,
      verticalDerivs j (kernel v fit.waves) (centerPoint e B t)=verticalDerivs j U (centerPoint e B t) := by
    have regular := old_chart_regular E.P.positive (Nat.lt_succ_self e) v w hB 0
      fit.waves fit.amplitudes fit.analytic fit.shape hU
    let line := fun t : ℝ => (t,(0:ℝ))
    have ht : Tendsto line (𝓝 0) (𝓝 (0,0)) := tendsto_id.prodMk_nhds tendsto_const_nhds
    have point (t : ℝ) : polyChart (centerHeight B e) e (e+1) (line t)=centerPoint e B t := by
      apply Complex.ext <;> simp only [polyChart,centerPoint,centerHeight,line,add_re,add_im,smul_re,smul_im,
        one_re,one_im,I_re,I_im,smul_eq_mul,mul_zero,mul_one,zero_add,add_zero]
    filter_upwards [jets j hj,nhdsWithin_le_nhds (ht.eventually regular),self_mem_nhdsWithin] with t zero han tp
    have hu := (han tp).1
    have hk := (han tp).2.1
    rw [point] at hu hk
    change directions (List.replicate j I) (U-kernel v fit.waves) _=0 at zero
    rw [directions_sub_analytic hu hk] at zero
    exact (sub_eq_zero.mp zero).symm
  have faces := corrected_terminal_companion_on_fit_lowRank hR L hLR hs E.P.positive (Nat.sub_pos_of_lt ep) v w hv hw
    (centerTail_analytic b (e+1) p) (centerTail_analytic E.b p E.p)
    ((centerTail_zero E.b pq).trans ((pfx p hpq).trans site)) hU φ V hV (ee ▸ shape) hG hQ car prior
    fit.waves fit.amplitudes fit.analytic fit.shape rows (by simpa only [e,ee] using nz)
  obtain ⟨m,P,A,ne,deg,lc,ha⟩ := faces (E.p-e) (by omega)
  apply retained_from_translated_fit E shift (Nat.add_sub_of_le (ep.trans pq).le) _ fit.waves fit.amplitudes
    fit.analytic fit.shape jets outputs m P A ne deg _ ha
  intro eq
  rw [lc eq]
  have fac : (0:ℝ)<L.val.factorial := by exact_mod_cast Nat.factorial_pos _
  simp only [posSign,div_pos_iff_of_pos_right fac,e,ee]

end MixedLoewner.PuiseuxSheets.MeasuredChart
