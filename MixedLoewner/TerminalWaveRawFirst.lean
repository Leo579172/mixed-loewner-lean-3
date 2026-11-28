import MixedLoewner.MeasuredTerminalCenter
import MixedLoewner.RankOneWaves

/-! First comparison from an actual raw terminal input at arbitrary rank. -/
noncomputable section
open Complex Filter Set Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Characteristic RamifiedTrace PolynomialSites

theorem terminal_raw_first_comparison (D : MeasuredChart) {p h d : ℕ} (L : Fin d) (hep : D.P.e<p)
    (hpq : p<D.p) (b : ℕ→ℝ) (tan : ∀ j≤D.P.e, b j=0) (agree : ∀ j<p, D.b j=b j)
    {a : ℝ} (site : D.b p=a)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i) (sum : ∑ i,w i=1)
    (U : ℂ→ℝ) (hU : AnalyticAt ℝ U 0) (proj : characteristicH v U =ᶠ[𝓝 0] realInput D.F)
    {G : ℝ×ℝ→ℝ} (hG : AnalyticAt ℝ G (0,a))
    (input : Carries (realCenter b p) D.P.e p (D.P.e*(d-1)+h+d*p) a U G)
    (nz : iteratedDeriv (d-1-L.val) (fun x=>G (0,x)) a≠0)
    (iso : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput D.F z=0 → characteristicY v w U z≠0) (assigned : SignedInduction.Assigned) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, D.FirstAlternative assigned L.val
      (posSign (iteratedDeriv (d-1-L.val) (fun x=>G (0,x)) a)) (characteristicY v w U) t := by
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
  obtain ⟨ψ,V,c,hc,shape,_,jets,faces⟩ := terminal_raw_companion_face
    (e:=e) (δ:=p-e) L D.P.positive (Nat.sub_pos_of_lt hep) v w hv hw
    (centerTail_analytic b (e+1) p) (centerTail_analytic D.b p D.p)
    ((centerTail_zero D.b hpq).trans site) hU hG car nz
  obtain ⟨m,Q,A,hQ,deg,lc,carry⟩ := faces (D.p-e) (Nat.sub_pos_of_lt (hep.trans hpq))
  have sign : Q.natDegree=L.val → posSign Q.leadingCoeff=posSign (iteratedDeriv (d-1-L.val) (fun x=>G (0,x)) a) := by
    intro eq
    rw [lc eq]
    simp only [posSign,mul_pos_iff_of_pos_left hc]
  have center (t : ℝ) : D.chart (t,0)=centerPoint e B t := by
    apply Complex.ext <;>
      simp only [chart,polyChart,centerPoint,shift,centerHeight,add_re,add_im,smul_re,smul_im,
        one_re,one_im,I_re,I_im,smul_eq_mul,mul_zero,mul_one,zero_add,add_zero,e]
  have hA (u : ℝ) : AnalyticAt ℝ A (0,u) ∧ A (0,u)=Q.eval u ∧
      Carries D.B e D.p m u (characteristicY v w (kernel v ψ)) A := by
    obtain ⟨ha,eq,hcar⟩ := carry u
    refine ⟨ha,eq,?_⟩
    rw [shift]
    simpa only [q0,B,old,path] using hcar
  obtain ⟨S,α,pos,raw,profile⟩ := D.fitted_primitive (by have := L.isLt; omega) (hep.trans hpq)
    (fun j hj => (agree j (hj.trans_lt hep)).trans (tan j hj)) v w sum U hU proj ψ V _
    (fun i => (shape i).1) (fun i => (shape i).2)
    (fun j hj => by simpa only [center,B,old,path] using jets j hj)
    m A (fun u => ⟨(hA u).1,(hA u).2.2⟩)
  let Y := characteristicY v w U
  let K := characteristicY v w (kernel v ψ)
  have hk : D.Fits K A m := fun u => ((hA u).2.2).mono (fun _ hz ht _ => hz ht)
  have hi : ∀ᶠ x : ℂ in 𝓝 0, x≠0 → realInput D.F x=0 → (Y x-K x)+K x≠0 := by simpa only [sub_add_cancel] using iso
  simpa only [K,sub_add_cancel] using D.first_weight_comparison assigned L.val _
    raw hk Q hQ pos profile (fun u=>⟨(hA u).1,(hA u).2.1⟩) deg sign hi

end MixedLoewner.PuiseuxSheets.MeasuredChart
