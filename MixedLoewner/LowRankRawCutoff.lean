import MixedLoewner.LowRankTerminalCompanion
import MixedLoewner.RetainedCutoffWitness

/-! # Raw terminal issuance at the effective normalization

Raw input rows construct the physical cutoff directly. The zero inherited
kernel then supplies the positive corrected response, including the
strictly later retained residual on all narrower descendant charts.
-/
noncomputable section
open Complex Filter Set Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
open Characteristic

theorem raw_terminal_at_cutoff_lowRank {d R e δ h s : ℕ}
    (hR : R<d) (L : Fin d) (hLR : L.val<R) (hs : s ≤ L.val)
    (he : 0 < e) (hδ : 0 < δ)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    {a : ℝ} {b path : ℝ → ℝ} (hb : AnalyticAt ℝ b 0) (hp : AnalyticAt ℝ path 0) (pa : path 0 = a)
    {F : ℂ → ℝ} (hF : AnalyticAt ℝ F 0) {G : ℝ × ℝ → ℝ} (hG : AnalyticAt ℝ G (0,a))
    (input : Carries (centerHeight b e) e (e+δ) (e*R+h+d*(e+δ)) a F G)
    (nz : iteratedDeriv (d-1-L.val) (fun u => G (0,u)) a ≠ 0) :
    let B := shiftedHeight b path δ
    let k := e*(d+R)
    ∃ (ψ V : Fin d → ℝ → ℝ) (c : ℝ), 0 < c ∧
      (∀ i, AnalyticAt ℝ (V i) 0 ∧ ∀ x, ψ i x=(x^(e:ℝ)⁻¹)^k * V i (x^(e:ℝ)⁻¹)) ∧
      (∀ j < d-s, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (F-kernel v ψ) (centerPoint e B t) = 0) ∧
      (∀ j < s, ∀ᶠ t in 𝓝[>] (0:ℝ), nextPhysical v w ψ j e B t = 0) ∧
      ∀ η, δ < η → ∃ (n : ℕ) (Q : ℝ[X]) (A : ℝ × ℝ → ℝ),
        Q ≠ 0 ∧ Q.natDegree ≤ L.val ∧
        (Q.natDegree = L.val → Q.leadingCoeff = c*iteratedDeriv (d-1-L.val) (fun u => G (0,u)) a) ∧
        ∀ u : ℝ, AnalyticAt ℝ A (0,u) ∧ A (0,u)=Q.eval u ∧
          Carries (centerHeight B e) e (e+η) n u (characteristicY v w (kernel v ψ)) A := by
  let B := shiftedHeight b path δ
  let k := e*(d+R)
  have hB := shiftedHeight_analytic hb hp δ
  let chart := polyChart (centerHeight b e) e (e+δ)
  have hc : AnalyticAt ℝ chart (0,a) := polyChart_center_analytic hb e _ a
  have h₀ : chart (0,a) = 0 := by simp [chart,polyChart,centerHeight,zero_pow he.ne',zero_pow (by omega : e+δ≠0)]
  have regular : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,a), 0 < p.1 → AnalyticAt ℝ F (chart p) :=
    ((h₀ ▸ hc.continuousAt.tendsto).eventually hF.eventually_analyticAt).mono fun _ h _ => h
  have center := shiftedHeight_point e δ hδ b path
  have hE : (k:ℝ)/e = ((d+R:ℕ):ℝ) := by
    have en : (e:ℝ) ≠ 0 := by exact_mod_cast he.ne'
    simp [k,en]
  choose C hC _ readings using fun j : Fin d => terminal_input_readings hp pa hG input regular j.val j.isLt.le
  let data := fun (j : Fin d) (t : ℝ) => if j.val < d-s then t^(h+(d-j.val)*δ)*C j t else 0
  have hdata (j : Fin d) : AnalyticAt ℝ (data j) 0 := by
    unfold data
    split_ifs
    · exact (analyticAt_id.pow _).mul (hC j)
    · exact analyticAt_const
  have hsk : e*(d+s)≤k := Nat.mul_le_mul_left e (by omega)
  obtain ⟨ψ,V,shape,raw⟩ := physical_mixed_kernel_at_rank (hs.trans_lt L.isLt) he v w hv hw k hsk hB data hdata
  have matchInputs (j : Fin d) (hj : j.val < d-s) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      verticalDerivs j.val (kernel v ψ) (centerPoint e B t) = verticalDerivs j.val F (centerPoint e B t) := by
    filter_upwards [raw,readings j] with t hr ht
    have hraw := hr.2 j
    simp only [physicalRow,mixedOrder,if_pos hj,data] at hraw
    rw [hraw,← mul_assoc,← pow_add,center,ht]
    congr 2
    have loss : e*j.val≤e*d := Nat.mul_le_mul_left e j.isLt.le
    have kd : k=e*d+e*R := by dsimp [k]; rw [Nat.mul_add]
    rw [kd,Nat.mul_add,Nat.mul_comm (d-j.val) e,Nat.mul_sub]
    omega
  let m := h+(L.val+1)*δ
  let E : ℝ := ((d+R:ℕ):ℝ)+(m:ℝ)/e
  have bound : ((d+L.val:ℕ):ℝ)≤E :=
    (Nat.cast_le.mpr (Nat.add_le_add_left hLR.le d)).trans
      (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg e)))
  let c := inputMultiplier_lowRank (L:=d-1-L.val) (r:=L.val) (by have := L.isLt; omega)
    v w hv hw E bound
  have cp : 0<c := inputMultiplier_lowRank_pos _ v w hv hw E bound
  have hpos : 0<c/(L.val.factorial:ℝ) := div_pos cp (by exact_mod_cast Nat.factorial_pos L.val)
  refine ⟨ψ,V,c/(L.val.factorial:ℝ),hpos,shape,?_,?_,?_⟩
  · intro j hj
    have reg := old_chart_regular he (Nat.lt_succ_self e) v w hB 0 ψ V
      (fun i => (shape i).1) (fun i => (shape i).2) hF
    let line := fun t : ℝ => (t,(0:ℝ))
    have ht : Tendsto line (𝓝 0) (𝓝 (0,0)) := tendsto_id.prodMk_nhds tendsto_const_nhds
    have eq (t : ℝ) : polyChart (centerHeight B e) e (e+1) (line t)=centerPoint e B t := by
      apply Complex.ext <;> simp only [polyChart,centerPoint,centerHeight,line,add_re,add_im,smul_re,smul_im,
        one_re,one_im,I_re,I_im,smul_eq_mul,mul_zero,mul_one,zero_add,add_zero]
    filter_upwards [nhdsWithin_le_nhds (ht.eventually reg),matchInputs ⟨j,by omega⟩ hj,self_mem_nhdsWithin] with t han match' ht
    have hf := (han ht).1
    have hk := (han ht).2.1
    rw [eq] at hf hk
    exact (directions_sub_analytic hf hk _).trans (sub_eq_zero.mpr match'.symm)
  · intro j hj
    let i : Fin d := ⟨d-s+j,by omega⟩
    have hl : ¬ i.val < d-s := by dsimp [i]; omega
    have val : i.val-(d-s)=j := by dsimp [i]; omega
    filter_upwards [raw] with t hraw
    simpa only [nextPhysical,physicalRow,mixedOrder,if_neg hl,data,val,mul_zero] using hraw.2 i
  · have zeroKernel : kernel v (fun _ _ => (0:ℝ))=(0:ℂ→ℝ) := by
      funext z
      simp [kernel,waves]
    have dirzero (cs : List ℂ) : directions cs (0:ℂ→ℝ)=0 := by
      induction cs with
      | nil => rfl
      | cons c cs ih => funext z; simp [directions,ih]
    have zeroY : characteristicY v w (kernel v (fun _ _ => (0:ℝ)))=(0:ℂ→ℝ) := by
      rw [zeroKernel]
      funext z
      simp [characteristicY,dirzero]
    have oldshape (i : Fin d) (x : ℝ) : (0:ℝ)=(x^(e:ℝ)⁻¹)^(e*(d+R))*(0:ℝ) := by simp
    have car : Carries (centerHeight b e) e (e+δ) (e*R+h+d*(e+δ)) a
        (F-kernel v (fun _ _ => (0:ℝ))) G := by simpa only [zeroKernel,sub_zero] using input
    have prior : Carries (centerHeight b e) e (e+δ) (e*R+L.val*δ+(m+1)) a
        (characteristicY v w (kernel v (fun _ _ => (0:ℝ)))) (fun _ => 0) := by
      rw [zeroY]
      exact Eventually.of_forall (fun p hp => by simp)
    have coeff : correctedRankCoefficient_lowRank R L hLR.le e δ h (m+1) v w hv hw
        (iteratedDeriv (d-1-L.val) (fun u => G (0,u)) a)
        (iteratedDeriv L.val (fun _ : ℝ => (0:ℝ)) a) =
        c*iteratedDeriv (d-1-L.val) (fun u => G (0,u)) a := by
      simp only [correctedRankCoefficient_lowRank,show h+(L.val+1)*δ=m from rfl,
        if_pos (Nat.le_succ m),if_neg (Nat.not_succ_le_self m),add_zero]
      rfl
    have nonzero : correctedRankCoefficient_lowRank R L hLR.le e δ h (m+1) v w hv hw
        (iteratedDeriv (d-1-L.val) (fun u => G (0,u)) a)
        (iteratedDeriv L.val (fun _ : ℝ => (0:ℝ)) a)≠0 := by
      rw [coeff]; exact mul_ne_zero cp.ne' nz
    have faces := corrected_terminal_companion_on_fit_lowRank hR L hLR hs he hδ v w hv hw hb hp pa hF
      (fun _ _=>0) (fun _ _=>0) (fun _=>analyticAt_const) oldshape hG analyticAt_const car prior
      ψ V (fun i=>(shape i).1) (fun i=>(shape i).2)
      (fun j hj => matchInputs ⟨j,by omega⟩ hj) nonzero
    intro η hη
    obtain ⟨n,Q,A,pn,pd,sgn,ha⟩ := faces η hη
    refine ⟨n,Q,A,pn,pd,fun dg => (sgn dg).trans ?_,ha⟩
    rw [coeff]
    ring

end MixedLoewner.RamifiedTrace

namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Characteristic RamifiedTrace PolynomialSites

/-- Initialize the hereditary signed witness at an actual terminal input
derivative. Its raw input readings construct every cutoff from zero to L. -/
theorem retainedCutoffWitness_of_raw (D : MeasuredChart) {p h d R : ℕ}
    (hR : R<d) (L : Fin d) (hLR : L.val<R) (hep : D.P.e<p)
    (hpq : p<D.p) (b : ℕ→ℝ) (tan : ∀ j≤D.P.e, b j=0) (agree : ∀ j<p, D.b j=b j)
    {a : ℝ} (site : D.b p=a) (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i)
    (U : ℂ→ℝ) (hU : AnalyticAt ℝ U 0) {G : ℝ×ℝ→ℝ} (hG : AnalyticAt ℝ G (0,a))
    (input : Carries (realCenter b p) D.P.e p (D.P.e*R+h+d*p) a U G)
    (nz : iteratedDeriv (d-1-L.val) (fun x=>G (0,x)) a≠0) :
    RetainedCutoffWitness R v w U D L.val (posSign (iteratedDeriv (d-1-L.val) (fun x=>G (0,x)) a)) := by
  refine ⟨hLR,hep.trans hpq,fun j hj => (agree j (hj.trans_lt hep)).trans (tan j hj),?_⟩
  intro E path s hs
  obtain ⟨ee,_,le,pfx⟩ := descendant_center_data path
  let e := E.P.e
  have ep : e < p := by simpa only [e,ee] using hep
  have pq := hpq.trans_le le
  let old := centerTail b (e+1) p
  let arc := centerTail E.b p E.p
  have tan' : ∀ j ≤ e, b j = 0 := by simpa only [e,ee] using tan
  have pref (j) (hj : j < p) := (pfx j (hj.trans hpq)).trans (agree j hj)
  have shift : E.B=centerHeight (shiftedHeight old arc (p-e)) e := measured_center_translation ep pq tan' pref
  have car : Carries (centerHeight old e) e (e+(p-e)) (e*R+h+d*(e+(p-e))) a U G := by
    rw [←realCenter_tangent_factor b ep tan',Nat.add_sub_of_le ep.le]
    simpa only [e,ee] using input
  obtain ⟨ψ,V,c,pos,shape,jets,out,faces⟩ := raw_terminal_at_cutoff_lowRank hR L hLR hs E.P.positive
    (Nat.sub_pos_of_lt ep) v w hv hw (centerTail_analytic b (e+1) p) (centerTail_analytic E.b p E.p)
    ((centerTail_zero E.b pq).trans ((pfx p hpq).trans site)) hU hG car nz
  obtain ⟨m,P,A,ne,deg,lc,ha⟩ := faces (E.p-e) (by omega)
  apply retained_from_translated_fit E shift (Nat.add_sub_of_le (ep.trans pq).le) _ ψ V
    (fun i => (shape i).1) (fun i => (shape i).2) jets out m P A ne deg _ ha
  intro eq
  rw [lc eq]
  simp only [posSign,mul_pos_iff_of_pos_left pos]

end MixedLoewner.PuiseuxSheets.MeasuredChart
