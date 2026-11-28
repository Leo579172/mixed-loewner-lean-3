import MixedLoewner.TerminalWaveComparison
import MixedLoewner.BelowDomain

/-! # Changing rank at a zero of the drift

Suppose the old companion participates at cutoff k. At a zero of its
comparison polynomial, a nonzero higher angular derivative of the old
companion supplies a new rank L>k. The derivative cannot be outside the
physical trace domain. At the new rank the contribution of the residual
input occurs strictly later, so the sign of this derivative is inherited. -/

noncomputable section
open Complex Filter Set Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
open Characteristic

private theorem trace_domain {r d : ℕ} (hr : r<d) (e δ : ℕ) :
    (e+δ)*r+(e*(2*d-1)-e*(d+r)) = e*(d-1)+r*δ := by
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show r+1≤d from hr)
  subst d
  rw [show 2*(r+1+s)-1=(r+1+s+r)+s by omega,Nat.mul_add,Nat.add_sub_cancel_left,
    show r+1+s-1=r+s by omega,Nat.add_mul,Nat.mul_add]
  ring

/-- A nonzero rank-L angular derivative of the old physical companion forces
its parent exponent to lie in the permitted rank-L domain. In particular,
an apparent negative old-column weight cannot occur at a genuine drift exit. -/
theorem old_drift_in_domain {d e δ n k : ℕ} (L : Fin d) (he : 0<e) (hδ : 0<δ) (hk : k<L.val)
    (v w : Fin d→ℝ) (hv : Function.Injective v) {a : ℝ} {b : ℝ→ℝ} (hb : AnalyticAt ℝ b 0)
    (φ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(e:ℝ)⁻¹)^(e*(2*d-1))*V i (x^(e:ℝ)⁻¹))
    {Q : ℝ×ℝ→ℝ} (hQ : AnalyticAt ℝ Q (0,a))
    (prev : Carries (centerHeight b e) e (e+δ) (e*(d-1)+k*δ+n) a (characteristicY v w (kernel v φ)) Q)
    (nz : iteratedDeriv L.val (fun x=>Q (0,x)) a≠0) : (L.val-k)*δ≤n := by
  by_contra! early
  let path := fun _ : ℝ => a
  let B := shiftedHeight b path δ
  have hB : AnalyticAt ℝ B 0 := shiftedHeight_analytic hb analyticAt_const δ
  have center (t) : centerPoint e B t=polyChart (centerHeight b e) e (e+δ) (t,path t) :=
    shiftedHeight_point e δ hδ b path t
  have within : e*(d-1)+k*δ+n < (e+δ)*L.val+(e*(2*d-1)-e*(d+L.val)) := by
    rw [trace_domain L.isLt]
    have mul : L.val*δ = k*δ+(L.val-k)*δ := by
      conv_lhs => rw [show L.val=k+(L.val-k) by omega,Nat.add_mul]
    omega
  have reg := old_chart_regular he (by omega : e<e+δ) v w hb a φ V hV shape
    (analyticAt_const (v:=(0:ℝ)) (x:=(0:ℂ)))
  exact nz (below_domain_derivative_zero L.isLt he le_rfl within v w hv hB (analyticAt_const (v:=a)) rfl
    (Eventually.of_forall center) V φ hV shape hQ prev (reg.mono fun _ hr ht => (hr ht).2.2.2))

/-- When rank L>k comes from a nonzero old drift derivative, the two-term
coefficient at L is exactly that derivative. -/
theorem correctedRankCoefficient_at_drift {d e δ h n k : ℕ} (L : Fin d) (hδ : 0<δ) (hk : k<L.val)
    (oldActive : n≤h+(k+1)*δ)
    (v w : Fin d→ℝ) (hv : Function.Injective v) (hw : ∀ i, 0<w i) (g q : ℝ) :
    correctedRankCoefficient L e δ h (n-(L.val-k)*δ) v w hv hw g q = q := by
  have lt : (k+1)*δ < (L.val+1)*δ := Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ hk) hδ
  have later : n-(L.val-k)*δ < h+(L.val+1)*δ := by omega
  simp [correctedRankCoefficient,not_le.mpr later,later.le]

end MixedLoewner.RamifiedTrace

namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Characteristic RamifiedTrace PolynomialSites

/-- The first comparison at a physical drift exit. The rank k+1+ord R
and its inherited sign are calculated from the actual old polynomial q.
Cancellation of the two terms at the earlier rank k is allowed. -/
theorem physical_drift_first_comparison (D : MeasuredChart) {p h n k d : ℕ} (hep : D.P.e<p)
    (hpq : p<D.p) (active : n≤h+(k+1)*(p-D.P.e))
    (b : ℕ→ℝ) (tan : ∀ j≤D.P.e, b j=0) (agree : ∀ j<p, D.b j=b j)
    {a : ℝ} (site : D.b p=a) (v w : Fin d→ℝ) (hv : Function.Injective v)
    (hw : ∀ i, 0<w i) (sum : ∑ i,w i=1)
    {U : ℂ→ℝ} {u : FormalMultilinearSeries ℝ ℂ ℝ} (hU : HasFPowerSeriesAt U u 0)
    (zero : ∀ l<2*d-1, u l=0) (proj : characteristicH v U =ᶠ[𝓝 0] realInput D.F)
    (φ V : Fin d→ℝ→ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x=(x^(D.P.e:ℝ)⁻¹)^(D.P.e*(2*d-1))*V i (x^(D.P.e:ℝ)⁻¹))
    {G Q : ℝ×ℝ→ℝ} (hG : AnalyticAt ℝ G (0,a)) (hQ : AnalyticAt ℝ Q (0,a))
    (input : Carries (realCenter b p) D.P.e p (D.P.e*(d-1)+h+d*p) a (U-kernel v φ) G)
    (prev : Carries (realCenter b p) D.P.e p (D.P.e*(d-1)+k*(p-D.P.e)+n) a
      (characteristicY v w (kernel v φ)) Q)
    (q : ℝ[X]) (degree : q.natDegree<d) (face : ∀ t, Q (0,t)=q.eval t)
    (iso : ∀ᶠ z : ℂ in 𝓝 0, z≠0 → realInput D.F z=0 → characteristicY v w U z≠0) :
    let R := (Polynomial.derivative^[k+1]) q
    let L := k+1+R.rootMultiplicity a
    R≠0 → L≤q.natDegree ∧ ∀ assigned : SignedInduction.Assigned, ∀ᶠ t : ℝ in 𝓝[>] 0,
      D.FirstAlternative assigned L (posSign (unitValue R a)) (characteristicY v w U) t := by
  intro R L hn
  let e := D.P.e
  let δ := p-D.P.e
  have hd : 0<δ := Nat.sub_pos_of_lt hep
  have eo : e+δ=p := Nat.add_sub_of_le hep.le
  have derivativeValue : iteratedDeriv L (fun x=>Q (0,x)) a =
      ((R.rootMultiplicity a).factorial:ℝ)*unitValue R a := by
    rw [show (fun x=>Q (0,x))=q.eval from funext face,Crossings.iterated_polynomial_eval]
    change ((Polynomial.derivative^[k+1+R.rootMultiplicity a]) q).eval a=_
    rw [Nat.add_comm (k+1),Function.iterate_add_apply]
    change ((Polynomial.derivative^[R.rootMultiplicity a]) R).eval a=_
    rw [Polynomial.eval_iterate_derivative_rootMultiplicity]
    simp only [nsmul_eq_mul,unitValue,reduced]
  have positive : (0:ℝ)<(R.rootMultiplicity a).factorial := by exact_mod_cast Nat.factorial_pos _
  have nz : iteratedDeriv L (fun x=>Q (0,x)) a≠0 := by
    rw [derivativeValue]; exact mul_ne_zero positive.ne' (unitValue_ne hn a)
  have rankDeg : L≤q.natDegree := by
    by_contra! gt
    apply nz
    rw [show (fun x=>Q (0,x))=q.eval from funext face,Crossings.iterated_polynomial_eval,iterate_derivative_eq_zero gt]
    exact eval_zero
  refine ⟨rankDeg,?_⟩
  let r : Fin d := ⟨L,rankDeg.trans_lt degree⟩
  have greater : k<r.val := by dsimp only [r,L]; omega
  have prior : Carries (centerHeight (centerTail b (e+1) p) e) e (e+δ) (e*(d-1)+k*δ+n) a
      (characteristicY v w (kernel v φ)) Q := by
    rw [←realCenter_tangent_factor b hep tan,eo]
    exact prev
  have lower := old_drift_in_domain r D.P.positive hd greater v w hv (centerTail_analytic b _ _) φ V hV shape hQ prior nz
  have mul : r.val*δ = k*δ+(r.val-k)*δ := by
    conv_lhs => rw [show r.val=k+(r.val-k) by omega,Nat.add_mul]
  have wt : e*(d-1)+r.val*δ+(n-(r.val-k)*δ) = e*(d-1)+k*δ+n := by omega
  have nextPrior : Carries (realCenter b p) e p (e*(d-1)+r.val*δ+(n-(r.val-k)*δ)) a
      (characteristicY v w (kernel v φ)) Q := by rw [wt]; exact prev
  have eq := correctedRankCoefficient_at_drift (e:=e) r hd greater active v w hv hw
    (iteratedDeriv (d-1-r.val) (fun x=>G (0,x)) a) (iteratedDeriv L (fun x=>Q (0,x)) a)
  have result := D.terminal_first_comparison r hep hpq b tan agree site v w hv hw sum hU zero proj
    φ V hV shape hG hQ input nextPrior iso (fun hh => nz (eq.symm.trans hh))
  rw [eq,derivativeValue] at result
  simpa only [posSign,mul_pos_iff_of_pos_left positive] using result

end MixedLoewner.PuiseuxSheets.MeasuredChart
