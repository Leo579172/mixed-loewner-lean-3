import MixedLoewner.ManuscriptMeasuredInduction
import MixedLoewner.TerminalWaveAllRanks
import MixedLoewner.MeasuredTerminalCenter

/-! # Cutoff kernels of a physical terminal assignment on every descendant

The initial fit uses the terminal input readings for its first d-s rows and
zero data for its s complementary rows. This also applies to a terminal
input with no prior kernel. -/
noncomputable section
open Complex Filter Set Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
open Characteristic
open private raw_exponent from MixedLoewner.TerminalRawFit

theorem raw_terminal_at_cutoff {d e δ h s : ℕ} (L : Fin d) (hs : s ≤ L.val)
    (he : 0 < e) (hδ : 0 < δ)
    (v w : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < w i)
    {a : ℝ} {b path : ℝ → ℝ} (hb : AnalyticAt ℝ b 0) (hp : AnalyticAt ℝ path 0) (pa : path 0 = a)
    {F : ℂ → ℝ} (hF : AnalyticAt ℝ F 0) {G : ℝ × ℝ → ℝ} (hG : AnalyticAt ℝ G (0,a))
    (input : Carries (centerHeight b e) e (e+δ) (e*(d-1)+h+d*(e+δ)) a F G)
    (nz : iteratedDeriv (d-1-L.val) (fun u => G (0,u)) a ≠ 0) :
    let B := shiftedHeight b path δ
    let k := e*(2*d-1)
    ∃ (ψ V : Fin d → ℝ → ℝ) (c : ℝ), 0 < c ∧
      (∀ i, AnalyticAt ℝ (V i) 0 ∧ ∀ x, ψ i x=(x^(e:ℝ)⁻¹)^k * V i (x^(e:ℝ)⁻¹)) ∧
      (∀ j < d-s, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j (F-kernel v ψ) (centerPoint e B t) = 0) ∧
      (∀ j < s, ∀ᶠ t in 𝓝[>] (0:ℝ), nextPhysical v w ψ j e B t = 0) ∧
      ∀ η, 0 < η → ∃ (n : ℕ) (Q : ℝ[X]) (A : ℝ × ℝ → ℝ),
        Q ≠ 0 ∧ Q.natDegree ≤ L.val ∧
        (Q.natDegree = L.val → Q.leadingCoeff = c*iteratedDeriv (d-1-L.val) (fun u => G (0,u)) a) ∧
        ∀ u : ℝ, AnalyticAt ℝ A (0,u) ∧ A (0,u)=Q.eval u ∧
          Carries (centerHeight B e) e (e+η) n u (characteristicY v w (kernel v ψ)) A := by
  let B := shiftedHeight b path δ
  let k := e*(2*d-1)
  have hB := shiftedHeight_analytic hb hp δ
  let chart := polyChart (centerHeight b e) e (e+δ)
  have hc : AnalyticAt ℝ chart (0,a) := polyChart_center_analytic hb e _ a
  have h₀ : chart (0,a) = 0 := by simp [chart,polyChart,centerHeight,zero_pow he.ne',zero_pow (by omega : e+δ≠0)]
  have regular : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,a), 0 < p.1 → AnalyticAt ℝ F (chart p) :=
    ((h₀ ▸ hc.continuousAt.tendsto).eventually hF.eventually_analyticAt).mono fun _ h _ => h
  have center := shiftedHeight_point e δ hδ b path
  have hE : (k:ℝ)/e = ((2*d-1:ℕ):ℝ) := by
    have en : (e:ℝ) ≠ 0 := by exact_mod_cast he.ne'
    simp [k,en]
  choose C hC _ readings using fun j : Fin d => terminal_input_readings hp pa hG input regular j.val j.isLt.le
  let data := fun (j : Fin d) (t : ℝ) => if j.val < d-s then t^(h+(d-j.val)*δ)*C j t else 0
  have hdata (j : Fin d) : AnalyticAt ℝ (data j) 0 := by
    unfold data
    split_ifs
    · exact (analyticAt_id.pow _).mul (hC j)
    · exact analyticAt_const
  obtain ⟨ψ,V,shape,raw⟩ := physical_mixed_kernel (hs.trans_lt L.isLt) he v w hv hw k le_rfl hB data hdata
  obtain ⟨U,hU,pull,reading⟩ := kernel_at_new_center_with_pull (r:=s) (hs.trans_lt L.isLt) he v w hv k le_rfl hB V ψ
    (fun i => (shape i).1) (fun i => (shape i).2)
  have matchInputs (j : Fin d) (hj : j.val < d-s) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      verticalDerivs j.val (kernel v ψ) (centerPoint e B t) = verticalDerivs j.val F (centerPoint e B t) := by
    filter_upwards [raw,readings j] with t hr ht
    have hraw := hr.2 j
    simp only [physicalRow,mixedOrder,if_pos hj,data] at hraw
    rw [hraw,← mul_assoc,← pow_add,center,ht]
    congr 2
    exact raw_exponent j.isLt e h δ
  have traceInputs (l : ℕ) (hl : l < d-s) : ∀ᶠ t in 𝓝[>] (0:ℝ), t^(k-e*l)*inputTrace v l e
      ((2*d-1:ℕ):ℝ) (fun i => centerMultiplier e (v i) B) U t =
      verticalDerivs l F (polyChart (centerHeight b e) e (e+δ) (t,path t)) := by
    let j : Fin d := ⟨l,by omega⟩
    filter_upwards [reading,matchInputs j hl] with t hread hfit
    have hj' := hread.1 j
    simp only [physicalRow,mixedOrder,if_pos (show j.val < d-s from hl),row_input _ _ _ _ _ j hl,hE] at hj'
    rw [← center t]
    exact hj'.symm.trans hfit
  have term (r : Fin d) (le : s ≤ r.val) := rank_of_terminal_rows r he hδ v w hv hw hB hp pa hG input regular
    U ψ (fun i => (hU i).1) pull (fun l hl => traceInputs l (by omega))
  obtain ⟨c,sc,mode⟩ := term L hs
  have hpos : 0 < c/(L.val.factorial:ℝ) := div_pos sc (by exact_mod_cast Nat.factorial_pos L.val)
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
  · intro η hη
    let m := fun (r : Fin d) => h+(r.val+1)*δ
    have higher (r : Fin d) (hr : L.val < r.val) : ∃ m' c', k+m L-e*d+η*L.val < k+m'-e*d+η*r.val ∧
        CarriesRank v w ψ r e k m' B c' := by
      obtain ⟨z,_,zr⟩ := term r (hs.trans hr.le)
      refine ⟨m r,_,?_,zr⟩
      have hm : (L.val+1)*δ ≤ (r.val+1)*δ := Nat.mul_le_mul_right δ (Nat.succ_le_succ hr.le)
      have hstrict := Nat.mul_lt_mul_of_pos_left hr hη
      dsimp only [m]
      omega
    obtain ⟨n,Q,A,pn,pd,sgn,ha⟩ := actual_rank_face L he (le_rfl : e*(2*d-1) ≤ k) hη
      v w hv hw hB U ψ (fun i => (hU i).1) pull (mul_ne_zero sc.ne' nz) mode higher
    exact ⟨n,Q,A,pn,pd,fun dg => (sgn dg).trans (by ring),ha⟩

end MixedLoewner.RamifiedTrace

namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Characteristic RamifiedTrace PolynomialSites

/-- The physical fit at one cutoff on one measured chart. -/
structure CutoffFit {d : ℕ} (v w : Fin d → ℝ) (U : ℂ → ℝ) (D : MeasuredChart)
    (s L : ℕ) (sg : Bool) where
  waves : Fin d → ℝ → ℝ
  amplitudes : Fin d → ℝ → ℝ
  analytic : ∀ i, AnalyticAt ℝ (amplitudes i) 0
  shape : ∀ i x, waves i x=(x^(D.P.e:ℝ)⁻¹)^(D.P.e*(2*d-1))*amplitudes i (x^(D.P.e:ℝ)⁻¹)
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
def PhysicalCutoffWitness {d : ℕ} (v w : Fin d → ℝ) (U : ℂ → ℝ) (D : MeasuredChart)
    (L : ℕ) (sg : Bool) : Prop :=
  L < d ∧ D.P.e < D.p ∧ (∀ j ≤ D.P.e, D.b j = 0) ∧
    ∀ E : MeasuredChart, D.Descendant E → ∀ s : ℕ, s ≤ L → Nonempty (CutoffFit v w U E s L sg)

theorem PhysicalCutoffWitness.descend {d : ℕ} {v w : Fin d → ℝ} {U : ℂ → ℝ}
    {D E : MeasuredChart} {L : ℕ} {sg : Bool} (h : PhysicalCutoffWitness v w U D L sg)
    (path : D.Descendant E) : PhysicalCutoffWitness v w U E L sg := by
  obtain ⟨ee,_,le,pfx⟩ := descendant_center_data path
  refine ⟨h.1,ee ▸ h.2.1.trans_le le,?_,fun H step => h.2.2.2 H (path.trans step)⟩
  intro j hj
  have ge := ee ▸ hj
  exact (pfx j (lt_of_le_of_lt ge h.2.1)).trans (h.2.2.1 j ge)

theorem from_translated_fit {d s L : ℕ} {v w : Fin d → ℝ} {U : ℂ → ℝ}
    (D : MeasuredChart) {B : ℝ → ℝ} (shift : D.B = centerHeight B D.P.e)
    {η : ℕ} (size : D.P.e + η = D.p) (sg : Bool)
    (ψ V : Fin d → ℝ → ℝ) (reg : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, ψ i x=(x^(D.P.e:ℝ)⁻¹)^(D.P.e*(2*d-1))*V i (x^(D.P.e:ℝ)⁻¹))
    (jets : ∀ j < d-s, ∀ᶠ t : ℝ in 𝓝[>] 0, verticalDerivs j (U-kernel v ψ) (centerPoint D.P.e B t) = 0)
    (out : ∀ j < s, ∀ᶠ t : ℝ in 𝓝[>] 0, nextPhysical v w ψ j D.P.e B t = 0)
    (m : ℕ) (P : ℝ[X]) (A : ℝ × ℝ → ℝ) (nz : P ≠ 0) (deg : P.natDegree ≤ L)
    (lead : P.natDegree=L → posSign P.leadingCoeff=sg)
    (profile : ∀ a : ℝ, AnalyticAt ℝ A (0,a) ∧ A (0,a)=P.eval a ∧
      Carries (centerHeight B D.P.e) D.P.e (D.P.e+η) m a (characteristicY v w (kernel v ψ)) A) :
    Nonempty (CutoffFit v w U D s L sg) := by
  have center (t : ℝ) : D.chart (t,0)=centerPoint D.P.e B t := by
    apply Complex.ext <;> simp only [chart,polyChart,centerPoint,shift,centerHeight,add_re,add_im,smul_re,smul_im,
      one_re,one_im,I_re,I_im,smul_eq_mul,mul_zero,mul_one,zero_add,add_zero]
  exact ⟨⟨ψ,V,reg,shape,fun j hj => by simpa only [center] using jets j hj,
    fun j hj => by simpa only [center,nextPhysical] using out j hj,m,P,A,nz,deg,lead,
    fun a => by simpa only [shift,size] using profile a⟩⟩

/-- Initialize the hereditary signed witness at an actual terminal input
derivative. Its raw input readings construct every cutoff from zero to L. -/
theorem physicalCutoffWitness_of_raw (D : MeasuredChart) {p h d : ℕ} (L : Fin d) (hep : D.P.e<p)
    (hpq : p<D.p) (b : ℕ→ℝ) (tan : ∀ j≤D.P.e, b j=0) (agree : ∀ j<p, D.b j=b j)
    {a : ℝ} (site : D.b p=a) (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i)
    (U : ℂ→ℝ) (hU : AnalyticAt ℝ U 0) {G : ℝ×ℝ→ℝ} (hG : AnalyticAt ℝ G (0,a))
    (input : Carries (realCenter b p) D.P.e p (D.P.e*(d-1)+h+d*p) a U G)
    (nz : iteratedDeriv (d-1-L.val) (fun x=>G (0,x)) a≠0) :
    PhysicalCutoffWitness v w U D L.val (posSign (iteratedDeriv (d-1-L.val) (fun x=>G (0,x)) a)) := by
  refine ⟨L.isLt,hep.trans hpq,fun j hj => (agree j (hj.trans_lt hep)).trans (tan j hj),?_⟩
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
  have car : Carries (centerHeight old e) e (e+(p-e)) (e*(d-1)+h+d*(e+(p-e))) a U G := by
    rw [←realCenter_tangent_factor b ep tan',Nat.add_sub_of_le ep.le]
    simpa only [e,ee] using input
  obtain ⟨ψ,V,c,pos,shape,jets,out,faces⟩ := raw_terminal_at_cutoff L hs E.P.positive
    (Nat.sub_pos_of_lt ep) v w hv hw (centerTail_analytic b (e+1) p) (centerTail_analytic E.b p E.p)
    ((centerTail_zero E.b pq).trans ((pfx p hpq).trans site)) hU hG car nz
  obtain ⟨m,P,A,ne,deg,lc,ha⟩ := faces (E.p-e) (Nat.sub_pos_of_lt (ep.trans pq))
  apply from_translated_fit E shift (Nat.add_sub_of_le (ep.trans pq).le) _ ψ V
    (fun i => (shape i).1) (fun i => (shape i).2) jets out m P A ne deg _ ha
  intro eq
  rw [lc eq]
  simp only [posSign,mul_pos_iff_of_pos_left pos]

/-- A noncancelling corrected coefficient from (M5) gives the same hereditary
witness, at every allowed cutoff and every center over the issuing site. -/
theorem physicalCutoffWitness_of_corrected (D : MeasuredChart) {p h n d : ℕ} (L : Fin d)
    (hep : D.P.e<p) (hpq : p<D.p) (b : ℕ→ℝ) (tan : ∀ j≤D.P.e, b j=0) (agree : ∀ j<p, D.b j=b j)
    {a : ℝ} (site : D.b p=a) (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i)
    {U : ℂ→ℝ} {u : FormalMultilinearSeries ℝ ℂ ℝ} (hU : HasFPowerSeriesAt U u 0)
    (zero : ∀ l<2*d-1, u l=0)
    (φ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(D.P.e:ℝ)⁻¹)^(D.P.e*(2*d-1))*V i (x^(D.P.e:ℝ)⁻¹))
    {G Q : ℝ×ℝ→ℝ} (hG : AnalyticAt ℝ G (0,a)) (hQ : AnalyticAt ℝ Q (0,a))
    (input : Carries (realCenter b p) D.P.e p (D.P.e*(d-1)+h+d*p) a (U-kernel v φ) G)
    (prev : Carries (realCenter b p) D.P.e p (D.P.e*(d-1)+L.val*(p-D.P.e)+n) a
      (characteristicY v w (kernel v φ)) Q) :
    let c := correctedRankCoefficient L D.P.e (p-D.P.e) h n v w hv hw
      (iteratedDeriv (d-1-L.val) (fun x=>G (0,x)) a) (iteratedDeriv L.val (fun x=>Q (0,x)) a)
    c≠0 → PhysicalCutoffWitness v w U D L.val (posSign c) := by
  dsimp only
  intro nz
  refine ⟨L.isLt,hep.trans hpq,fun j hj => (agree j (hj.trans_lt hep)).trans (tan j hj),?_⟩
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
  have car : Carries (centerHeight old e) e (e+(p-e)) (e*(d-1)+h+d*(e+(p-e))) a (U-kernel v φ) G := by
    rw [←realCenter_tangent_factor b ep tan',Nat.add_sub_of_le ep.le]
    simpa only [e,ee] using input
  have prior : Carries (centerHeight old e) e (e+(p-e)) (e*(d-1)+L.val*(p-e)+n) a
      (characteristicY v w (kernel v φ)) Q := by
    rw [←realCenter_tangent_factor b ep tan',Nat.add_sub_of_le ep.le]
    simpa only [e,ee] using prev
  obtain ⟨ψ,V',reg,shape',jets,out,faces⟩ := corrected_terminal_companion_at_cutoff L hs E.P.positive
    (Nat.sub_pos_of_lt ep) v w hv hw (centerTail_analytic b (e+1) p) (centerTail_analytic E.b p E.p)
    ((centerTail_zero E.b pq).trans ((pfx p hpq).trans site)) hU zero φ V hV (ee ▸ shape) hG hQ car prior (by simpa only [e,ee] using nz)
  obtain ⟨m,P,A,ne,deg,lc,ha⟩ := faces (E.p-e) (by omega)
  apply from_translated_fit E shift (Nat.add_sub_of_le (ep.trans pq).le) _ ψ V' reg shape' jets out m P A ne deg _ ha
  intro eq
  rw [lc eq]
  have fac : (0:ℝ)<L.val.factorial := by exact_mod_cast Nat.factorial_pos _
  simp only [posSign,div_pos_iff_of_pos_right fac,e,ee]

/-- Transfer a corrected rank using the cutoff fits that the incoming assignment
already supplies on this subtree. The same waves acquire the new signed
companion bound through (M5), with no global Taylor assumption on U. -/
theorem physicalCutoffWitness_of_corrected_on_assignment (D : MeasuredChart) {p h n d : ℕ} (L : Fin d)
    (hep : D.P.e<p) (hpq : p<D.p) (b : ℕ→ℝ) (tan : ∀ j≤D.P.e, b j=0) (agree : ∀ j<p, D.b j=b j)
    {a : ℝ} (site : D.b p=a) (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i)
    {U : ℂ→ℝ} (hU : AnalyticAt ℝ U 0)
    {K : ℕ} {sg : Bool} (old : PhysicalCutoffWitness v w U D K sg) (lower : L.val ≤ K)
    (φ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(D.P.e:ℝ)⁻¹)^(D.P.e*(2*d-1))*V i (x^(D.P.e:ℝ)⁻¹))
    {G Q : ℝ×ℝ→ℝ} (hG : AnalyticAt ℝ G (0,a)) (hQ : AnalyticAt ℝ Q (0,a))
    (input : Carries (realCenter b p) D.P.e p (D.P.e*(d-1)+h+d*p) a (U-kernel v φ) G)
    (prev : Carries (realCenter b p) D.P.e p (D.P.e*(d-1)+L.val*(p-D.P.e)+n) a
      (characteristicY v w (kernel v φ)) Q) :
    let c := correctedRankCoefficient L D.P.e (p-D.P.e) h n v w hv hw
      (iteratedDeriv (d-1-L.val) (fun x=>G (0,x)) a) (iteratedDeriv L.val (fun x=>Q (0,x)) a)
    c≠0 → PhysicalCutoffWitness v w U D L.val (posSign c) := by
  dsimp only
  intro nz
  refine ⟨L.isLt,hep.trans hpq,fun j hj => (agree j (hj.trans_lt hep)).trans (tan j hj),?_⟩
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
  have car : Carries (centerHeight parentCenter e) e (e+(p-e)) (e*(d-1)+h+d*(e+(p-e))) a (U-kernel v φ) G := by
    rw [←realCenter_tangent_factor b ep tan',Nat.add_sub_of_le ep.le]
    simpa only [e,ee] using input
  have prior : Carries (centerHeight parentCenter e) e (e+(p-e)) (e*(d-1)+L.val*(p-e)+n) a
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
  have faces := corrected_terminal_companion_on_fit L hs E.P.positive (Nat.sub_pos_of_lt ep) v w hv hw
    (centerTail_analytic b (e+1) p) (centerTail_analytic E.b p E.p)
    ((centerTail_zero E.b pq).trans ((pfx p hpq).trans site)) hU φ V hV (ee ▸ shape) hG hQ car prior
    fit.waves fit.amplitudes fit.analytic fit.shape rows (by simpa only [e,ee] using nz)
  obtain ⟨m,P,A,ne,deg,lc,ha⟩ := faces (E.p-e) (by omega)
  apply from_translated_fit E shift (Nat.add_sub_of_le (ep.trans pq).le) _ fit.waves fit.amplitudes
    fit.analytic fit.shape jets outputs m P A ne deg _ ha
  intro eq
  rw [lc eq]
  have fac : (0:ℝ)<L.val.factorial := by exact_mod_cast Nat.factorial_pos _
  simp only [posSign,div_pos_iff_of_pos_right fac,e,ee]

end MixedLoewner.PuiseuxSheets.MeasuredChart
