import MixedLoewner.RetainedCorrectedWitness
import MixedLoewner.LowRankDriftDomain
import MixedLoewner.LowRankMovingPolynomial
import MixedLoewner.ManuscriptDriftChild

/-! # Actual retained child assignments in the pure and drift alternatives

The first surviving old-companion derivative fixes the new rank and sign.
The corrected witness transports that sign with the full residual controlled.
-/
noncomputable section
open Polynomial Complex Filter Set
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open RamifiedTrace Characteristic PolynomialSites

theorem retainedPolynomial_measured_child_on_assignment {d Rmax h n : ℕ} (D : MeasuredChart) (hR : Rmax<d) (k : Fin d)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i)
    {a : ℝ} 
    {U : ℂ→ℝ} (hU : AnalyticAt ℝ U 0) {L : ℕ} {sg : Bool}
    (incoming : RetainedCutoffWitness Rmax v w U D L sg) (bound : k.val≤L)
    (φ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(D.P.e:ℝ)⁻¹)^(D.P.e*(d+Rmax))*V i (x^(D.P.e:ℝ)⁻¹))
    {G Q : ℝ×ℝ→ℝ} (hG : AnalyticAt ℝ G (0,a)) (hQ : AnalyticAt ℝ Q (0,a))
    (input : Carries D.B D.P.e D.p (D.P.e*Rmax+h+d*D.p) a (U-kernel v φ) G)
    (prev : Carries D.B D.P.e D.p (D.P.e*Rmax+k.val*(D.p-D.P.e)+n) a (characteristicY v w (kernel v φ)) Q)
    (f q : ℝ[X]) (face : ∀ x, G (0,x)=f.eval x) (oldFace : ∀ x, Q (0,x)=q.eval x) :
    let C := movingCutoffPolynomial_lowRank Rmax k (bound.trans incoming.1.le) D.P.e (D.p-D.P.e) h n v w hv hw f q
    C≠0 → C.rootMultiplicity a=0 → RetainedCutoffWitness Rmax v w U (D.child a) k.val (posSign (unitValue C a)) := by
  intro C hC hz
  let c := C.eval a
  have val : c=unitValue C a := by
    simpa only [hz,pow_zero,one_mul,unitValue] using eval_from_unit C a a
  have hn : c≠0 := val ▸ unitValue_ne hC a
  rw [←val]
  have hep := incoming.2.1
  have tan := incoming.2.2.1
  have eq : c = correctedRankCoefficient_lowRank Rmax k (bound.trans incoming.1.le) D.P.e (D.p-D.P.e) h n v w hv hw
      (iteratedDeriv (d-1-k.val) (fun x=>G (0,x)) a) (iteratedDeriv k.val (fun x=>Q (0,x)) a) := by
    rw [show (fun x=>G (0,x))=f.eval from funext face,
      show (fun x=>Q (0,x))=q.eval from funext oldFace]
    exact movingCutoffPolynomial_lowRank_eval Rmax k (bound.trans incoming.1.le) D.P.e (D.p-D.P.e) h n v w hv hw f q a
  rw [eq] at hn ⊢
  apply retainedCutoffWitness_of_corrected_on_assignment (D.child a) hR k (bound.trans_lt incoming.1) hep (show D.p<D.p+1 by omega) D.b tan
    (fun i hi => by simp [child,nextCenter,hi.ne]) (show (D.child a).b D.p=a by simp [child,nextCenter])
    v w hv hw hU (incoming.descend (Descendant.root.child a)) bound φ V hV shape hG hQ input prev hn

/-- A nonzero drift issues its first surviving sign while reusing the inherited fit. -/
theorem retainedDrift_measured_child_on_assignment {d Rmax h n k : ℕ} (D : MeasuredChart) (hR : Rmax<d)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i)
    {a : ℝ} 
    {U : ℂ→ℝ} (hU : AnalyticAt ℝ U 0) {L : ℕ} {sg : Bool}
    (incoming : RetainedCutoffWitness Rmax v w U D L sg)
    (φ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(D.P.e:ℝ)⁻¹)^(D.P.e*(d+Rmax))*V i (x^(D.P.e:ℝ)⁻¹))
    {G Q : ℝ×ℝ→ℝ} (hG : AnalyticAt ℝ G (0,a)) (hQ : AnalyticAt ℝ Q (0,a))
    (input : Carries D.B D.P.e D.p (D.P.e*Rmax+h+d*D.p) a (U-kernel v φ) G)
    (prev : Carries D.B D.P.e D.p (D.P.e*Rmax+k*(D.p-D.P.e)+n) a (characteristicY v w (kernel v φ)) Q)
    (q : ℝ[X]) (degree : q.natDegree≤L) (face : ∀ x, Q (0,x)=q.eval x) :
    let R := movingCutoffDrift k (D.p-D.P.e) h n q
    let j := k+R.rootMultiplicity a+1
    R≠0 → j≤q.natDegree ∧ RetainedCutoffWitness Rmax v w U (D.child a) j (posSign (unitValue R a)) := by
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
  let J : Fin d := ⟨j,(jle.trans_lt incoming.1).trans hR⟩
  have jR : J.val<Rmax := jle.trans_lt incoming.1
  have lt : k<J.val := by dsimp only [J,j]; omega
  have read : iteratedDeriv J.val (fun x=>Q (0,x)) a=c := by
    rw [show (fun x=>Q (0,x))=q.eval from funext face,Crossings.iterated_polynomial_eval]
    exact top
  have fac : (0:ℝ)<r.factorial := by exact_mod_cast Nat.factorial_pos _
  have cn : c≠0 := mul_ne_zero fac.ne' (unitValue_ne hn a)
  have p0 : e+δ=D.p := Nat.add_sub_of_le hep.le
  have eq : D.B=centerHeight b e := realCenter_tangent_factor D.b hep tan
  have prior : Carries (centerHeight b e) e (e+δ) (e*Rmax+k*δ+n) a (characteristicY v w (kernel v φ)) Q := by
    rw [←eq,p0]; exact prev
  have domain := old_drift_in_domain_lowRank J jR.le D.P.positive hδ lt v w hv (centerTail_analytic _ _ _)
    φ V hV shape hQ prior (read ▸ cn)
  have mul : J.val*δ=k*δ+(J.val-k)*δ := by
    conv_lhs => rw [show J.val=k+(J.val-k) by omega,Nat.add_mul]
  have wt : e*Rmax+J.val*δ+(n-(J.val-k)*δ)=e*Rmax+k*δ+n := by omega
  have nextPrior : Carries D.B e D.p (e*Rmax+J.val*δ+(n-(J.val-k)*δ)) a (characteristicY v w (kernel v φ)) Q := by
    rw [wt]; exact prev
  have val := correctedRankCoefficient_lowRank_at_drift (e:=e) J jR.le hδ lt active v w hv hw
    (iteratedDeriv (d-1-J.val) (fun x=>G (0,x)) a) (iteratedDeriv J.val (fun x=>Q (0,x)) a)
  have issued := retainedCutoffWitness_of_corrected_on_assignment (D.child a) hR J jR hep
    (show D.p<D.p+1 by omega) D.b tan (fun i hi => by simp [child,nextCenter,hi.ne])
    (show (D.child a).b D.p=a by simp [child,nextCenter]) v w hv hw hU
    (incoming.descend (Descendant.root.child a)) jle φ V hV shape hG hQ input nextPrior
  dsimp only at issued
  change correctedRankCoefficient_lowRank Rmax J jR.le e δ h (n-(J.val-k)*δ) v w hv hw _ _≠0 →
    RetainedCutoffWitness Rmax v w U (D.child a) J.val (posSign (correctedRankCoefficient_lowRank Rmax J jR.le e δ h (n-(J.val-k)*δ) v w hv hw _ _)) at issued
  rw [val,read] at issued
  refine ⟨rank,?_⟩
  simpa only [c,posSign,mul_pos_iff_of_pos_left fac] using issued cn

end MixedLoewner.PuiseuxSheets.MeasuredChart
