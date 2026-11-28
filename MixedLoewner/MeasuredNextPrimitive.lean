import MixedLoewner.ManuscriptConsecutiveFits
import MixedLoewner.ManuscriptCutoffFaces
import MixedLoewner.MovingCutoffPolynomial
import MixedLoewner.MeasuredSilentAbsorption
import MixedLoewner.AdjacentCutoffCoefficient

/-! # The no-drift branch of (M4) on independently selected physical fits -/
noncomputable section
open Complex Filter Set Polynomial
open scoped Topology BigOperators Polynomial
namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Characteristic RamifiedTrace

private theorem fitted_scale {d e h n δ : ℕ} (r : Fin d) (he : 0<e)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i,0<w i)
    (active : h+(r.val+1)*δ≤n) :
    fittedRankMultiplier (k:=e*(2*d-1)) r he le_rfl v w hv hw h δ=
      cutoffInputScale r e δ h n v w hv hw := by
  let m := h+(r.val+1)*δ
  have eq : ((e*(2*d-1)+m:ℕ):ℝ)/e=((2*d-1:ℕ):ℝ)+(m:ℝ)/e := by
    rw [Nat.cast_add,Nat.cast_mul,add_div,mul_div_cancel_left₀ _ (by exact_mod_cast he.ne')]
  unfold fittedRankMultiplier cutoffInputScale correctedRankCoefficient
  dsimp only
  change inputMultiplier _ _ _ _ _ (((e*(2*d-1)+m:ℕ):ℝ)/e) _ = _
  simp only [eq,if_pos active,mul_one,mul_zero,ite_self,add_zero,m]

/-- For a nonzero actual rank, its angular Taylor monomial updates the
old boundary polynomial and its physical residual simultaneously. -/
theorem CutoffFit.next_primitive_of_pair {d L : ℕ} {sg : Bool} {v w : Fin d→ℝ} {U : ℂ→ℝ}
    {D : MeasuredChart} (r : Fin d) (T : CutoffFit v w U D r.val L sg)
    (T' : CutoffFit v w U D (r.val+1) L sg) (depth : D.P.e<D.p)
    (tan : ∀ i≤D.P.e,D.b i=0) (hv : Function.Injective v) (hw : ∀ i,0<w i)
    (M : PhysicalRankPair r D.P.e (D.P.e*(2*d-1)) v w hv hw D.baseHeight (fun i x=>T.waves i x-T'.waves i x))
    (floor : D.P.e*(d-1)≤D.K) (F : ℝ[X]) (G : ℝ×ℝ→ℝ)
    (input : ∀ a : ℝ, AnalyticAt ℝ G (0,a) ∧ G (0,a)=F.eval a ∧
      Carries D.B D.P.e D.p (D.K+d*D.p) a (U-kernel v T.waves) G) :
    let δ := D.p-D.P.e
    let h := D.K-D.P.e*(d-1)
    let n := T.weight-D.P.e*(d-1)-r.val*δ
    let β := cutoffInputScale r D.P.e δ h n v w hv hw
    0<β → h+(r.val+1)*δ≤M.order →
    (∀ a : ℝ, (if M.order=h+(r.val+1)*δ then M.companionCoeff else 0)=
      if n≤h+(r.val+1)*δ then iteratedDeriv r.val T.polynomial.eval a else 0) →
    ∃ (F' : ℝ[X]) (N : ℝ×ℝ→ℝ),
      (∀ a : ℝ, AnalyticAt ℝ N (0,a) ∧ N (0,a)=F'.eval a ∧
        Carries D.B D.P.e D.p (D.K+d*D.p) a (U-kernel v T'.waves) N) ∧
      movingCutoffPolynomial r D.P.e δ h n v w hv hw F T.polynomial =
        C β*(derivative^[d-1-r.val]) F' := by
  intro δ h n β pos pure scalar
  let e := D.P.e
  let ℓ := d-1-r.val
  let m := h+(r.val+1)*δ
  let k := e*(2*d-1)
  have hδ : 0<δ := Nat.sub_pos_of_lt depth
  have scale : e+δ=D.p := Nat.add_sub_of_le depth.le
  have prev : e*(d-1)+h=D.K := Nat.add_sub_of_le floor
  have dim : 2*d-1=d-1+d := by have := r.isLt; omega
  have wt : k+h+d*δ=D.K+d*D.p := by
    rw [←prev,←scale]
    simp only [k,dim,Nat.mul_add,Nat.mul_comm d e]
    omega
  have old (a : ℝ) : AnalyticAt ℝ G (0,a) ∧ Carries (centerHeight D.baseHeight e) e (e+δ)
      (k+h+d*δ) a (U-kernel v T.waves) G := by
    rw [wt,scale,D.centerHeight_baseHeight tan]
    exact ⟨(input a).1,(input a).2.2⟩
  have αeq := fitted_scale r D.P.positive v w hv hw ((cutoffInputScale_pos_iff ..).mp pos)
  obtain ⟨N,u⟩ := M.absorb_cutoff D.P.positive le_rfl hδ pure U old
  let F' := F + (if M.order=m then C (M.inputCoeff/(ℓ.factorial:ℝ))*X^ℓ else 0)
  have atN (a : ℝ) : N (0,a)=F'.eval a := by
    rw [(u a).2.2.1,(input a).2.1]
    change F.eval a + (if M.order=m then a^ℓ*(M.inputCoeff/(ℓ.factorial:ℝ)) else 0)=_
    by_cases tie : M.order=m
    · simp only [F',if_pos tie,eval_add,eval_mul,eval_C,eval_pow,eval_X,mul_comm]
    · simp only [F',if_neg tie,add_zero,eval_zero]
  refine ⟨F',N,fun a=>⟨(u a).1,atN a,?_⟩,Polynomial.funext fun a=>?_⟩
  · have fit := (u a).2.1
    change Carries (centerHeight D.baseHeight e) e (e+δ) (k+h+d*δ) a (U-kernel v T'.waves) N at fit
    rw [wt,scale,D.centerHeight_baseHeight tan] at fit
    exact fit
  · have fit := (u a).2.2.2.2
    rw [funext atN,show (fun x=>G (0,x))=F.eval from funext fun x=>(input x).2.1,αeq,scalar a,
      Crossings.iterated_polynomial_eval,Crossings.iterated_polynomial_eval] at fit
    change (C β*(derivative^[ℓ]) F + (if n≤m then (derivative^[r.val]) T.polynomial else 0)).eval a=
      (C β*(derivative^[ℓ]) F').eval a
    change β*((derivative^[ℓ]) F').eval a=β*((derivative^[ℓ]) F).eval a+
      (if n≤m then iteratedDeriv r.val T.polynomial.eval a else 0) at fit
    by_cases act : n≤m
    · simp only [eval_add,eval_mul,eval_C,if_pos act]
      simpa only [if_pos act,Crossings.iterated_polynomial_eval] using fit.symm
    · simp only [eval_add,eval_mul,eval_C,if_neg act,eval_zero,add_zero]
      simpa only [if_neg act,add_zero] using fit.symm


/-- The true primitive required by the signed induction on every
positive-input, no-drift cutoff. Both fits may be supplied independently.
The integration constant is recovered from their actual physical waves. -/
theorem CutoffFit.next_primitive {d L : ℕ} {sg : Bool} {v w : Fin d→ℝ} {U : ℂ→ℝ}
    {D : MeasuredChart} (r : Fin d) (T : CutoffFit v w U D r.val L sg)
    (T' : CutoffFit v w U D (r.val+1) L sg) (hL : L<d) (depth : D.P.e<D.p)
    (tan : ∀ i≤D.P.e,D.b i=0) (hv : Function.Injective v) (hw : ∀ i,0<w i)
    (hU : AnalyticAt ℝ U 0) (floor : D.P.e*(d-1)≤D.K) (F : ℝ[X]) (G : ℝ×ℝ→ℝ)
    (input : ∀ a : ℝ, AnalyticAt ℝ G (0,a) ∧ G (0,a)=F.eval a ∧
      Carries D.B D.P.e D.p (D.K+d*D.p) a (U-kernel v T.waves) G) :
    let δ := D.p-D.P.e
    let h := D.K-D.P.e*(d-1)
    let n := T.weight-D.P.e*(d-1)-r.val*δ
    let β := cutoffInputScale r D.P.e δ h n v w hv hw
    0<β → movingCutoffDrift r.val δ h n T.polynomial=0 →
    ∃ (F' : ℝ[X]) (N : ℝ×ℝ→ℝ),
      (∀ a : ℝ, AnalyticAt ℝ N (0,a) ∧ N (0,a)=F'.eval a ∧
        Carries D.B D.P.e D.p (D.K+d*D.p) a (U-kernel v T'.waves) N) ∧
      movingCutoffPolynomial r D.P.e δ h n v w hv hw F T.polynomial =
        C β*(derivative^[d-1-r.val]) F' := by
  intro δ h n β pos drift
  rcases consecutive_cutoff_fit_pair r hv hw hU tan T T' with silent|unit
  · obtain ⟨_,eq,out⟩ := CutoffFit.absorb_silent_rank r T T' hL depth tan hv hw silent h n _ F G input drift
    exact ⟨F,G,out,eq⟩
  · let M := Classical.choice unit
    have domain := (T.normalized_domain hv hL depth tan).2.2.2
    have weight : T.weight=D.P.e*(d-1)+r.val*δ+n := by
      change D.P.e*(d-1)+r.val*δ≤T.weight at domain
      dsimp only [n]
      omega
    obtain ⟨pure,coef⟩ := CutoffFit.absorption_coefficient D r depth tan v w hv hw U T T' M h n weight
      ((cutoffInputScale_pos_iff ..).mp pos) drift
    exact CutoffFit.next_primitive_of_pair r T T' depth tan hv hw M floor F G input pos pure coef

end MixedLoewner.PuiseuxSheets.MeasuredChart
