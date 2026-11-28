import MixedLoewner.MovingCutoffPolynomial
import MixedLoewner.TerminalWaveDrift
import MixedLoewner.TerminalCutoffWitness
import MixedLoewner.ManuscriptPolynomialSites

/-! The nonzero-drift exit in §5, case (3.2).  The first nonvanishing
derivative of the old companion fixes both the issued rank and its sign
for every lower cutoff on every descendant. -/
noncomputable section
open Polynomial Complex Filter Set
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
open Characteristic PolynomialSites

/-- The old companion terms of ranks strictly between the current comparison
and its new rank vanish. The first surviving term has the right-hand sign of R. -/
theorem movingCutoffDrift_first_jet {k δ h n : ℕ} (q : ℝ[X]) (a : ℝ) :
    let R := movingCutoffDrift k δ h n q
    let r := R.rootMultiplicity a
    let j := k+r+1
    R≠0 → n≤h+(k+1)*δ ∧ j≤q.natDegree ∧
      (∀ i : ℕ, k < i → i < j → ((derivative^[i]) q).eval a=0) ∧
      ((derivative^[j]) q).eval a = (r.factorial:ℝ)*unitValue R a := by
  intro R r j hn
  have active : n≤h+(k+1)*δ := by
    by_contra h
    simp [R,movingCutoffDrift,h] at hn
  have ident : R=(derivative^[k+1]) q := by simp [R,movingCutoffDrift,active]
  have jets (i : ℕ) : (derivative^[k+1+i]) q = (derivative^[i]) R := by
    rw [ident,Nat.add_comm (k+1),Function.iterate_add_apply]
  have top : ((derivative^[j]) q).eval a=(r.factorial:ℝ)*unitValue R a := by
    rw [show j=k+1+r by dsimp only [j]; omega,jets,eval_iterate_derivative_rootMultiplicity]
    simp only [r,nsmul_eq_mul,unitValue,reduced]
  have nonzero : ((derivative^[j]) q).eval a≠0 := by
    rw [top]
    exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero r) (unitValue_ne hn _)
  refine ⟨active,?_,?_,top⟩
  · by_contra! bigger
    exact nonzero (by rw [iterate_derivative_eq_zero bigger,eval_zero])
  · intro i lo hi
    rw [show i=k+1+(i-(k+1)) by omega,jets]
    exact isRoot_iterate_derivative_of_lt_rootMultiplicity (by dsimp only [j,r] at hi; omega)

/-- At the common zero of §5(3.2), the order and local sign of C, and the
jump of CR, come from the actual polynomial drift. -/
theorem drift_early_primitive {A C R : ℝ[X]} {a α : ℝ} {m k : ℕ}
    (hA : A≠0) (hC : C≠0) (hR : R≠0) (hα : 0≤α) (hd : C.derivative=Polynomial.C α*A+R)
    (common : A.rootMultiplicity a=m+k) (vanish : C.eval a=0)
    (early : R.rootMultiplicity a<m+k) :
    C.rootMultiplicity a=R.rootMultiplicity a+1 ∧
    posSign (unitValue C a)=posSign (unitValue R a) ∧ faceJump C R a=1 := by
  have tne {p : ℝ[X]} (hp : p ≠ 0) : taylor a p ≠ 0 :=
    fun h => hp (taylor_injective a (h.trans (map_zero _).symm))
  have pos := rootMultiplicity_pos'.mpr ⟨hC,vanish⟩
  have order := PolynomialDrift.derivativeLeading (taylor a A) (taylor a C) (taylor a R)
    α hα (tne hC) (tne hR) (PolynomialDrift.translateDerivative a α A C R hd)
    (by simpa only [taylor_order hC] using pos)
    (Or.inl (by simpa only [taylor_order hR,taylor_order hA,common] using early))
  simp only [taylor_order hC,taylor_order hR,taylor_sign hC,taylor_sign hR] at order
  refine ⟨order.1,order.2,?_⟩
  rw [faceJump_eq_productJump hC hR,order.1,order.2]
  simp [Drift.productJump,show (R.rootMultiplicity a+1+R.rootMultiplicity a)%2=1 by omega]

/-- Every descendant has a matched fit at each cutoff through j and a
nonzero companion face of degree at most j. The full-degree coefficient is
computed exactly. This packages the input and output traces together. -/
def DriftChildFit {d : ℕ} (e η s j : ℕ) (B : ℝ→ℝ) (v w : Fin d→ℝ)
    (U : ℂ→ℝ) (c : ℝ) : Prop :=
  ∃ ψ W : Fin d→ℝ→ℝ, (∀ i, AnalyticAt ℝ (W i) 0) ∧
      (∀ i x, ψ i x=(x^(e:ℝ)⁻¹)^(e*(2*d-1))*W i (x^(e:ℝ)⁻¹)) ∧
      (∀ i<d-s, ∀ᶠ t : ℝ in 𝓝[>] 0, verticalDerivs i (U-kernel v ψ) (centerPoint e B t)=0) ∧
      (∀ i<s, ∀ᶠ t : ℝ in 𝓝[>] 0, nextPhysical v w ψ i e B t=0) ∧
      ∃ (n' : ℕ) (P : ℝ[X]) (A : ℝ×ℝ→ℝ), P≠0 ∧ P.natDegree≤j ∧
        (P.natDegree=j → P.leadingCoeff=c/(j.factorial:ℝ)) ∧
        ∀ u : ℝ, AnalyticAt ℝ A (0,u) ∧ A (0,u)=P.eval u ∧
          Carries (centerHeight B e) e (e+η) n' u (characteristicY v w (kernel v ψ)) A

/-- M6 for the new rank j = k + ord R + 1. Neither the sign nor
an ordering assumption on the measured input side is supplied by the caller. -/
theorem movingCutoffDrift_child_grant {d e δ h n k : ℕ} (he : 0<e) (hδ : 0<δ)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i)
    {a : ℝ} {b : ℝ→ℝ} (hb : AnalyticAt ℝ b 0)
    {U : ℂ→ℝ} {u : FormalMultilinearSeries ℝ ℂ ℝ} (hU : HasFPowerSeriesAt U u 0)
    (zero : ∀ l<2*d-1, u l=0)
    (φ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(e:ℝ)⁻¹)^(e*(2*d-1))*V i (x^(e:ℝ)⁻¹))
    {G Q : ℝ×ℝ→ℝ} (hG : AnalyticAt ℝ G (0,a)) (hQ : AnalyticAt ℝ Q (0,a))
    (input : Carries (centerHeight b e) e (e+δ) (e*(d-1)+h+d*(e+δ)) a (U-kernel v φ) G)
    (prev : Carries (centerHeight b e) e (e+δ) (e*(d-1)+k*δ+n) a (characteristicY v w (kernel v φ)) Q)
    (q : ℝ[X]) (degree : q.natDegree<d) (face : ∀ x, Q (0,x)=q.eval x) :
    let R := movingCutoffDrift k δ h n q
    let r := R.rootMultiplicity a
    let j := k+r+1
    let c := (r.factorial:ℝ)*unitValue R a
    R≠0 → j≤q.natDegree ∧ posSign c=posSign (unitValue R a) ∧
      (∀ i : ℕ, k < i → i < j → ((derivative^[i]) q).eval a=0) ∧
      ∀ (path : ℝ→ℝ), AnalyticAt ℝ path 0 → path 0=a → ∀ s≤j, ∀ η : ℕ, δ < η →
        DriftChildFit e η s j (shiftedHeight b path δ) v w U c := by
  intro R r j c hn
  obtain ⟨active,rank,lower,top⟩ := movingCutoffDrift_first_jet q a hn
  have facpos : (0:ℝ)<r.factorial := by exact_mod_cast Nat.factorial_pos r
  refine ⟨rank,?_,lower,?_⟩
  · simp only [c,posSign,mul_pos_iff_of_pos_left facpos]
  intro path hp pa s hs η hη
  let L : Fin d := ⟨j,rank.trans_lt degree⟩
  have lt : k<L.val := by dsimp only [L,j]; omega
  have read : iteratedDeriv L.val (fun x=>Q (0,x)) a=c := by
    rw [show (fun x=>Q (0,x))=q.eval from funext face,Crossings.iterated_polynomial_eval]
    exact top
  have cn : c≠0 := mul_ne_zero facpos.ne' (unitValue_ne hn a)
  have domain := old_drift_in_domain L he hδ lt v w hv hb φ V hV shape hQ prev (read ▸ cn)
  have mul : L.val*δ=k*δ+(L.val-k)*δ := by
    conv_lhs => rw [show L.val=k+(L.val-k) by omega,Nat.add_mul]
  have wt : e*(d-1)+L.val*δ+(n-(L.val-k)*δ)=e*(d-1)+k*δ+n := by omega
  have prior : Carries (centerHeight b e) e (e+δ) (e*(d-1)+L.val*δ+(n-(L.val-k)*δ)) a
      (characteristicY v w (kernel v φ)) Q := by rw [wt]; exact prev
  have eqn := correctedRankCoefficient_at_drift (e:=e) L hδ lt active v w hv hw
    (iteratedDeriv (d-1-L.val) (fun x=>G (0,x)) a) (iteratedDeriv L.val (fun x=>Q (0,x)) a)
  rw [read] at eqn
  have issued := corrected_terminal_companion_at_cutoff L hs he hδ v w hv hw hb hp pa hU zero φ V
    hV shape hG hQ input prior
  dsimp only at issued
  rw [read,eqn] at issued
  obtain ⟨ψ,W,ha,sh,inp,out,fit⟩ := issued cn
  exact ⟨ψ,W,ha,sh,inp,out,fit η hη⟩
end MixedLoewner.RamifiedTrace

namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open RamifiedTrace Characteristic PolynomialSites

set_option maxHeartbeats 700000 in
/-- If a site issues one response on every finer analytic center, it supplies
the witness used by induction on its actual measured child and descendants. -/
theorem cutoffWitness_at_child {d j : ℕ} (D : MeasuredChart) (a : ℝ) (hj : j<d)
    (v w : Fin d→ℝ) (U : ℂ→ℝ) (c : ℝ)
    (hep : D.P.e<D.p) (tan : ∀ i≤D.P.e, D.b i=0)
    (issuer : ∀ p : ℝ→ℝ, AnalyticAt ℝ p 0 → p 0=a → ∀ s≤j, ∀ η : ℕ, D.p-D.P.e < η →
      DriftChildFit D.P.e η s j
        (shiftedHeight (centerTail D.b (D.P.e+1) D.p) p (D.p-D.P.e)) v w U c) :
    PhysicalCutoffWitness v w U (D.child a) j (posSign c) := by
  refine ⟨hj,show D.P.e<D.p+1 by omega,?_,?_⟩
  · intro i hi
    change i≤D.P.e at hi
    simpa [child,nextCenter,(show i≠D.p by omega)] using tan i hi
  intro E reachable s hs
  obtain ⟨ee,_,depth,pfx⟩ := descendant_center_data reachable
  change E.P.e=D.P.e at ee
  change D.p+1≤E.p at depth
  have earlier (i : ℕ) (hi : i<D.p) : E.b i=D.b i := by
    have agree := pfx i (by change i<D.p+1; omega)
    simpa [child,nextCenter,hi.ne] using agree
  have atSite : E.b D.p=a := by
    have agree := pfx D.p (by change D.p<D.p+1; omega)
    simpa [child,nextCenter] using agree
  let path := centerTail E.b D.p E.p
  let B := shiftedHeight (centerTail D.b (D.P.e+1) D.p) path (D.p-D.P.e)
  have shift : E.B=centerHeight B E.P.e := by
    rw [ee]
    exact measured_center_translation hep (by omega) tan earlier
  have issued := issuer path (centerTail_analytic _ _ _)
    ((centerTail_zero _ (by omega : D.p<E.p)).trans atSite) s hs (E.p-D.P.e) (by omega)
  change DriftChildFit D.P.e (E.p-D.P.e) s j B v w U c at issued
  rw [←ee] at issued
  obtain ⟨ψ,W,reg,shape,jets,out,m,P,A,ne,deg,lc,measure⟩ := issued
  have fine : E.P.e<E.p := by omega
  apply from_translated_fit (v:=v) (w:=w) (U:=U) E shift (Nat.add_sub_of_le fine.le) (posSign c) ψ W reg shape jets out
    m P A ne deg _ measure
  intro hdeg
  rw [lc hdeg]
  have fac : (0:ℝ)<j.factorial := by exact_mod_cast Nat.factorial_pos _
  simp only [posSign,div_pos_iff_of_pos_right fac]

/-- Issuance on the measured child at a zero of C. The same exact rank and
sign work on all its descendants. The hypothesis r<m+k is needed only for
the signed jump calculation, not for the transfer of the witness itself. -/
theorem movingCutoffDrift_measured_child {d h n k : ℕ} (D : MeasuredChart)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i)
    {a : ℝ} (hep : D.P.e<D.p) (tan : ∀ i≤D.P.e, D.b i=0)
    {U : ℂ→ℝ} {u : FormalMultilinearSeries ℝ ℂ ℝ} (hU : HasFPowerSeriesAt U u 0)
    (zero : ∀ l<2*d-1, u l=0)
    (φ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(D.P.e:ℝ)⁻¹)^(D.P.e*(2*d-1))*V i (x^(D.P.e:ℝ)⁻¹))
    {G Q : ℝ×ℝ→ℝ} (hG : AnalyticAt ℝ G (0,a)) (hQ : AnalyticAt ℝ Q (0,a))
    (input : Carries D.B D.P.e D.p (D.P.e*(d-1)+h+d*D.p) a (U-kernel v φ) G)
    (prev : Carries D.B D.P.e D.p (D.P.e*(d-1)+k*(D.p-D.P.e)+n) a (characteristicY v w (kernel v φ)) Q)
    (q : ℝ[X]) (degree : q.natDegree<d) (face : ∀ x, Q (0,x)=q.eval x) :
    let R := movingCutoffDrift k (D.p-D.P.e) h n q
    let j := k+R.rootMultiplicity a+1
    R≠0 → j≤q.natDegree ∧ PhysicalCutoffWitness v w U (D.child a) j (posSign (unitValue R a)) := by
  intro R j hr
  let e := D.P.e
  let δ := D.p-e
  let old := centerTail D.b (e+1) D.p
  have p0 : e+δ=D.p := Nat.add_sub_of_le hep.le
  have hδ : 0<δ := Nat.sub_pos_of_lt hep
  have eq : D.B=centerHeight old e := realCenter_tangent_factor D.b hep tan
  have inp : Carries (centerHeight old e) e (e+δ) (e*(d-1)+h+d*(e+δ)) a (U-kernel v φ) G := by
    rw [←eq,p0]; exact input
  have prior : Carries (centerHeight old e) e (e+δ) (e*(d-1)+k*δ+n) a (characteristicY v w (kernel v φ)) Q := by
    rw [←eq,p0]; exact prev
  obtain ⟨bound,sg,_,issue⟩ := movingCutoffDrift_child_grant D.P.positive hδ v w hv hw
    (centerTail_analytic _ _ _) hU zero φ V hV shape hG hQ inp prior q degree face hr
  refine ⟨bound,?_⟩
  rw [←sg]
  exact cutoffWitness_at_child D a (bound.trans_lt degree) v w U _ hep tan issue

/-- The companion exit at C(a) nonzero in the pure and drift alternatives
issues the computed sign at rank k on the actual measured child. -/
theorem movingCutoffPolynomial_measured_child {d h n : ℕ} (D : MeasuredChart) (k : Fin d)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i)
    {a : ℝ} (hep : D.P.e<D.p) (tan : ∀ i≤D.P.e, D.b i=0)
    {U : ℂ→ℝ} {u : FormalMultilinearSeries ℝ ℂ ℝ} (hU : HasFPowerSeriesAt U u 0)
    (zero : ∀ l<2*d-1, u l=0)
    (φ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(D.P.e:ℝ)⁻¹)^(D.P.e*(2*d-1))*V i (x^(D.P.e:ℝ)⁻¹))
    {G Q : ℝ×ℝ→ℝ} (hG : AnalyticAt ℝ G (0,a)) (hQ : AnalyticAt ℝ Q (0,a))
    (input : Carries D.B D.P.e D.p (D.P.e*(d-1)+h+d*D.p) a (U-kernel v φ) G)
    (prev : Carries D.B D.P.e D.p (D.P.e*(d-1)+k.val*(D.p-D.P.e)+n) a (characteristicY v w (kernel v φ)) Q)
    (f q : ℝ[X]) (face : ∀ x, G (0,x)=f.eval x) (oldFace : ∀ x, Q (0,x)=q.eval x) :
    let c := (movingCutoffPolynomial k D.P.e (D.p-D.P.e) h n v w hv hw f q).eval a
    c≠0 → PhysicalCutoffWitness v w U (D.child a) k.val (posSign c) := by
  intro c hn
  have eq : c = correctedRankCoefficient k D.P.e (D.p-D.P.e) h n v w hv hw
      (iteratedDeriv (d-1-k.val) (fun x=>G (0,x)) a) (iteratedDeriv k.val (fun x=>Q (0,x)) a) := by
    rw [show (fun x=>G (0,x))=f.eval from funext face,
      show (fun x=>Q (0,x))=q.eval from funext oldFace]
    exact movingCutoffPolynomial_eval k D.P.e (D.p-D.P.e) h n v w hv hw f q a
  rw [eq] at hn ⊢
  apply physicalCutoffWitness_of_corrected (D.child a) k hep (show D.p<D.p+1 by omega) D.b tan
    (fun i hi => by simp [child,nextCenter,hi.ne]) (show (D.child a).b D.p=a by simp [child,nextCenter])
    v w hv hw hU zero φ V hV shape hG hQ input prev hn

/-- A common site with nonzero comparison value takes the rank-k assignment from M4. -/
theorem movingCutoffPolynomial_measured_child_on_assignment {d h n : ℕ} (D : MeasuredChart) (k : Fin d)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i)
    {a : ℝ} 
    {U : ℂ→ℝ} (hU : AnalyticAt ℝ U 0) {L : ℕ} {sg : Bool}
    (incoming : PhysicalCutoffWitness v w U D L sg) (bound : k.val≤L)
    (φ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(D.P.e:ℝ)⁻¹)^(D.P.e*(2*d-1))*V i (x^(D.P.e:ℝ)⁻¹))
    {G Q : ℝ×ℝ→ℝ} (hG : AnalyticAt ℝ G (0,a)) (hQ : AnalyticAt ℝ Q (0,a))
    (input : Carries D.B D.P.e D.p (D.P.e*(d-1)+h+d*D.p) a (U-kernel v φ) G)
    (prev : Carries D.B D.P.e D.p (D.P.e*(d-1)+k.val*(D.p-D.P.e)+n) a (characteristicY v w (kernel v φ)) Q)
    (f q : ℝ[X]) (face : ∀ x, G (0,x)=f.eval x) (oldFace : ∀ x, Q (0,x)=q.eval x) :
    let C := movingCutoffPolynomial k D.P.e (D.p-D.P.e) h n v w hv hw f q
    C≠0 → C.rootMultiplicity a=0 → PhysicalCutoffWitness v w U (D.child a) k.val (posSign (unitValue C a)) := by
  intro C hC hz
  let c := C.eval a
  have val : c=unitValue C a := by
    simpa only [hz,pow_zero,one_mul,unitValue] using eval_from_unit C a a
  have hn : c≠0 := val ▸ unitValue_ne hC a
  rw [←val]
  have hep := incoming.2.1
  have tan := incoming.2.2.1
  have eq : c = correctedRankCoefficient k D.P.e (D.p-D.P.e) h n v w hv hw
      (iteratedDeriv (d-1-k.val) (fun x=>G (0,x)) a) (iteratedDeriv k.val (fun x=>Q (0,x)) a) := by
    rw [show (fun x=>G (0,x))=f.eval from funext face,
      show (fun x=>Q (0,x))=q.eval from funext oldFace]
    exact movingCutoffPolynomial_eval k D.P.e (D.p-D.P.e) h n v w hv hw f q a
  rw [eq] at hn ⊢
  apply physicalCutoffWitness_of_corrected_on_assignment (D.child a) k hep (show D.p<D.p+1 by omega) D.b tan
    (fun i hi => by simp [child,nextCenter,hi.ne]) (show (D.child a).b D.p=a by simp [child,nextCenter])
    v w hv hw hU (incoming.descend (Descendant.root.child a)) bound φ V hV shape hG hQ input prev hn

/-- A nonzero drift issues its first surviving sign while reusing the inherited fit. -/
theorem movingCutoffDrift_measured_child_on_assignment {d h n k : ℕ} (D : MeasuredChart)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i)
    {a : ℝ} 
    {U : ℂ→ℝ} (hU : AnalyticAt ℝ U 0) {L : ℕ} {sg : Bool}
    (incoming : PhysicalCutoffWitness v w U D L sg)
    (φ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(D.P.e:ℝ)⁻¹)^(D.P.e*(2*d-1))*V i (x^(D.P.e:ℝ)⁻¹))
    {G Q : ℝ×ℝ→ℝ} (hG : AnalyticAt ℝ G (0,a)) (hQ : AnalyticAt ℝ Q (0,a))
    (input : Carries D.B D.P.e D.p (D.P.e*(d-1)+h+d*D.p) a (U-kernel v φ) G)
    (prev : Carries D.B D.P.e D.p (D.P.e*(d-1)+k*(D.p-D.P.e)+n) a (characteristicY v w (kernel v φ)) Q)
    (q : ℝ[X]) (degree : q.natDegree≤L) (face : ∀ x, Q (0,x)=q.eval x) :
    let R := movingCutoffDrift k (D.p-D.P.e) h n q
    let j := k+R.rootMultiplicity a+1
    R≠0 → j≤q.natDegree ∧ PhysicalCutoffWitness v w U (D.child a) j (posSign (unitValue R a)) := by
  intro R j hn
  let e := D.P.e
  let δ := D.p-e
  let b := centerTail D.b (e+1) D.p
  let r := R.rootMultiplicity a
  let c := (r.factorial:ℝ)*unitValue R a
  have hep := incoming.2.1
  have tan := incoming.2.2.1
  have hδ : 0<δ := Nat.sub_pos_of_lt hep
  obtain ⟨active,rank,_,top⟩ := movingCutoffDrift_first_jet q a hn
  have jle : j≤L := rank.trans degree
  let J : Fin d := ⟨j,jle.trans_lt incoming.1⟩
  have lt : k<J.val := by dsimp only [J,j]; omega
  have read : iteratedDeriv J.val (fun x=>Q (0,x)) a=c := by
    rw [show (fun x=>Q (0,x))=q.eval from funext face,Crossings.iterated_polynomial_eval]
    exact top
  have fac : (0:ℝ)<r.factorial := by exact_mod_cast Nat.factorial_pos _
  have cn : c≠0 := mul_ne_zero fac.ne' (unitValue_ne hn a)
  have p0 : e+δ=D.p := Nat.add_sub_of_le hep.le
  have eq : D.B=centerHeight b e := realCenter_tangent_factor D.b hep tan
  have prior : Carries (centerHeight b e) e (e+δ) (e*(d-1)+k*δ+n) a (characteristicY v w (kernel v φ)) Q := by
    rw [←eq,p0]; exact prev
  have domain := old_drift_in_domain J D.P.positive hδ lt v w hv (centerTail_analytic _ _ _)
    φ V hV shape hQ prior (read ▸ cn)
  have mul : J.val*δ=k*δ+(J.val-k)*δ := by
    conv_lhs => rw [show J.val=k+(J.val-k) by omega,Nat.add_mul]
  have wt : e*(d-1)+J.val*δ+(n-(J.val-k)*δ)=e*(d-1)+k*δ+n := by omega
  have nextPrior : Carries D.B e D.p (e*(d-1)+J.val*δ+(n-(J.val-k)*δ)) a (characteristicY v w (kernel v φ)) Q := by
    rw [wt]; exact prev
  have val := correctedRankCoefficient_at_drift (e:=e) J hδ lt active v w hv hw
    (iteratedDeriv (d-1-J.val) (fun x=>G (0,x)) a) (iteratedDeriv J.val (fun x=>Q (0,x)) a)
  have issued := physicalCutoffWitness_of_corrected_on_assignment (D.child a) J hep
    (show D.p<D.p+1 by omega) D.b tan (fun i hi => by simp [child,nextCenter,hi.ne])
    (show (D.child a).b D.p=a by simp [child,nextCenter]) v w hv hw hU
    (incoming.descend (Descendant.root.child a)) jle φ V hV shape hG hQ input nextPrior
  dsimp only at issued
  change correctedRankCoefficient J e δ h (n-(J.val-k)*δ) v w hv hw _ _≠0 →
    PhysicalCutoffWitness v w U (D.child a) J.val (posSign (correctedRankCoefficient J e δ h (n-(J.val-k)*δ) v w hv hw _ _)) at issued
  rw [val,read] at issued
  refine ⟨rank,?_⟩
  simpa only [c,posSign,mul_pos_iff_of_pos_left fac] using issued cn

end MixedLoewner.PuiseuxSheets.MeasuredChart
