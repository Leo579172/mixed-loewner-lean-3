import MixedLoewner.MeasuredTerminalCenter
import MixedLoewner.RankOneWaves

/-! # Signed rank-one comparison throughout a measured terminal packet

A nonzero derivative of order d−2 of the actual input face at a parent
site fixes the comparison sign on every finer center above that site.
Matching waves and their leading polynomial are constructed on each center.
The signed induction then gives the charge bound for the entire packet. -/

noncomputable section
open Complex Filter Set Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Characteristic RamifiedTrace PolynomialSites

theorem descendant_center_data {D E : MeasuredChart} (h : D.Descendant E) :
    E.P.e = D.P.e ∧ E.F = D.F ∧ D.p ≤ E.p ∧ ∀ j<D.p, E.b j=D.b j := by
  induction h with
  | root => exact ⟨rfl,rfl,le_rfl,fun _ _ => rfl⟩
  | @child E h a ih =>
    refine ⟨ih.1,ih.2.1,by change D.p≤E.p+1; omega,?_⟩
    intro j hj
    have ne : j≠E.p := by have := ih.2.2.1; omega
    simpa only [child,nextCenter,if_neg ne] using ih.2.2.2 j hj

private theorem terminal_rankOne_decision (D : MeasuredChart) {e p h d : ℕ}
    (hd : 1<d) (ee : D.P.e=e) (hep : e<p) (hpq : p<D.p)
    (b : ℕ→ℝ) (tan : ∀ j≤e, b j=0) (agree : ∀ j<p, D.b j=b j)
    {a : ℝ} (site : D.b p=a)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i) (sum : ∑ i,w i=1)
    (U : ℂ→ℝ) (hU : AnalyticAt ℝ U 0) (proj : characteristicH v U =ᶠ[𝓝 0] realInput D.F)
    {G : ℝ×ℝ→ℝ} (hG : AnalyticAt ℝ G (0,a))
    (input : Carries (realCenter b p) e p (e*(d-1)+h+d*p) a U G)
    (nz : iteratedDeriv (d-2) (fun x=>G (0,x)) a≠0)
    (iso : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput D.F z=0 → characteristicY v w U z≠0) :
    D.RankOneDecision (characteristicY v w U) (posSign (iteratedDeriv (d-2) (fun x=>G (0,x)) a)) := by
  subst e
  let e := D.P.e
  let old := centerTail b (e+1) p
  let path := centerTail D.b p D.p
  let B := shiftedHeight old path (p-e)
  have ep : e≤p := hep.le
  have p0 : e+(p-e)=p := Nat.add_sub_of_le ep
  have q0 : e+(D.p-e)=D.p := Nat.add_sub_of_le (ep.trans hpq.le)
  have shift : D.B=centerHeight B e := measured_center_translation hep hpq tan agree
  have car : Carries (centerHeight old e) e (e+(p-e)) (e*(d-1)+h+d*(e+(p-e))) a U G := by
    rw [←realCenter_tangent_factor b hep tan,p0]
    exact input
  let L : Fin d := ⟨1,hd⟩
  have nz' : iteratedDeriv (d-1-L.val) (fun x=>G (0,x)) a≠0 := by
    simpa only [L,show d-1-1=d-2 by omega] using nz
  obtain ⟨ψ,V,c,hc,shape,_,jets,faces⟩ := terminal_raw_companion_face
    (e:=e) (δ:=p-e) L D.P.positive (Nat.sub_pos_of_lt hep) v w hv hw
    (centerTail_analytic b (e+1) p) (centerTail_analytic D.b p D.p)
    ((centerTail_zero D.b hpq).trans site) hU hG car nz'
  obtain ⟨m,Q,A,hQ,deg,lc,carry⟩ := faces (D.p-e) (Nat.sub_pos_of_lt (hep.trans hpq))
  have sign : Q.natDegree=1 → posSign Q.leadingCoeff=posSign (iteratedDeriv (d-2) (fun x=>G (0,x)) a) := by
    intro eq
    rw [lc eq]
    simp only [L,show d-1-1=d-2 by omega,posSign,mul_pos_iff_of_pos_left hc]
  have center (t : ℝ) : D.chart (t,0)=centerPoint e B t := by
    apply Complex.ext <;>
      simp only [chart,polyChart,centerPoint,shift,centerHeight,add_re,add_im,smul_re,smul_im,
        one_re,one_im,I_re,I_im,smul_eq_mul,mul_zero,mul_one,zero_add,add_zero,e]
  apply D.rankOne_of_fitted_waves (by omega) (hep.trans hpq)
    (fun j hj => (agree j (hj.trans_lt hep)).trans (tan j hj)) v w sum U hU proj _ ψ V _ (fun i => (shape i).1)
    (fun i => (shape i).2) _ m Q A hQ deg sign _ iso
  · intro j hj
    simpa only [center,B,old,path] using jets j hj
  · intro u
    obtain ⟨ha,eq,hcar⟩ := carry u
    refine ⟨ha,eq,?_⟩
    rw [shift]
    simpa only [q0,B,old,path] using hcar

/-- Signed charge bound on any measured packet over a physical input site
with nonzero derivative of order d−2. No normalized waves, descendant
decisions or terminal comparison signs are supplied as hypotheses. -/
theorem terminal_rankOne_measure (D : MeasuredChart) {p h d : ℕ} (hd : 1<d) (hep : D.P.e<p)
    (hpq : p<D.p) (b : ℕ→ℝ) (tan : ∀ j≤D.P.e, b j=0) (agree : ∀ j<p, D.b j=b j)
    {a : ℝ} (site : D.b p=a)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i) (sum : ∑ i,w i=1)
    (U : ℂ→ℝ) (hU : AnalyticAt ℝ U 0) (proj : characteristicH v U =ᶠ[𝓝 0] realInput D.F)
    {G : ℝ×ℝ→ℝ} (hG : AnalyticAt ℝ G (0,a))
    (input : Carries (realCenter b p) D.P.e p (D.P.e*(d-1)+h+d*p) a U G)
    (nz : iteratedDeriv (d-2) (fun x=>G (0,x)) a≠0)
    (iso : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput D.F z=0 → characteristicY v w U z≠0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, D.measure (characteristicY v w U) t ≤
      D.rankOneCap (posSign (iteratedDeriv (d-2) (fun x=>G (0,x)) a)) := by
  apply D.rankOne_induction
  intro E below _
  obtain ⟨e,f,le,pfx⟩ := descendant_center_data below
  exact terminal_rankOne_decision E hd e hep (hpq.trans_le le) b tan
    (fun j hj => (pfx j (hj.trans hpq)).trans (agree j hj)) ((pfx p hpq).trans site)
    v w hv hw sum U hU (f ▸ proj) hG input nz (f ▸ iso)

end MixedLoewner.PuiseuxSheets.MeasuredChart
