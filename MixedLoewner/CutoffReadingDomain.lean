import MixedLoewner.TerminalCutoffWitness
import MixedLoewner.TerminalWaveDrift
import MixedLoewner.RamifiedF1Cap

/-! A measured cutoff face has no angular coefficients before its cutoff.
Its largest nonzero coefficient also gives the normalized weight domain. -/
noncomputable section
open Complex Polynomial Filter Set
open scoped Topology BigOperators
namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Characteristic RamifiedTrace

private theorem trace_domain {r d : ℕ} (hr : r<d) (e δ : ℕ) :
    (e+δ)*r+(e*(2*d-1)-e*(d+r)) = e*(d-1)+r*δ := by
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show r+1≤d from hr)
  subst d
  rw [show 2*(r+1+s)-1=(r+1+s+r)+s by omega,Nat.mul_add,Nat.add_sub_cancel_left,
    show r+1+s-1=r+s by omega,Nat.add_mul,Nat.mul_add]
  ring

theorem CutoffFit.normalized_domain {d k L : ℕ} {sg : Bool} {D : MeasuredChart}
    {v w : Fin d→ℝ} {U : ℂ→ℝ} (T : CutoffFit v w U D k L sg) (hv : Function.Injective v)
    (hL : L<d) (hep : D.P.e<D.p) (tan : ∀ i≤D.P.e, D.b i=0) :
    (∀ i<k, T.polynomial.coeff i=0) ∧ k≤T.polynomial.natDegree ∧
    (derivative^[k]) T.polynomial≠0 ∧ D.P.e*(d-1)+k*(D.p-D.P.e)≤T.weight := by
  classical
  let e := D.P.e
  let δ := D.p-e
  let b := centerTail D.b (e+1) D.p
  let q := T.polynomial
  let m := q.natDegree
  have eq : D.B=centerHeight b e := realCenter_tangent_factor D.b hep tan
  have eqp : e+δ=D.p := Nat.add_sub_of_le hep.le
  have reg := old_chart_regular D.P.positive hep v w (centerTail_analytic D.b (e+1) D.p) 0
    T.waves T.amplitudes T.analytic T.shape (analyticAt_const (v:=(0:ℝ)) (x:=(0:ℂ)))
  have regular := reg.mono fun z hz ht => (hz ht).2.2.2
  have fac : (fun x=>T.profile (0,x))=q.eval := funext (fun x => (T.measured x).2.1)
  have jets (j : ℕ) : iteratedDeriv j (fun x=>T.profile (0,x)) 0=(j.factorial:ℝ)*q.coeff j := by
    rw [fac,Crossings.iterated_polynomial_eval]
    change ((derivative^[j]) q).eval 0 = _
    rw [←coeff_zero_eq_eval_zero,coeff_iterate_derivative]
    simp [Nat.descFactorial_self,nsmul_eq_mul]
  have car := (T.measured 0).2.2
  rw [eq] at car
  have low (i : ℕ) (hi : i<k) : q.coeff i=0 := by
    obtain ⟨C,hC,c0,trace⟩ := carried_descendant_trace (analyticAt_const (v:=(0:ℝ))) rfl
      (T.measured 0).1 car regular i
    have output := T.companionJets i hi
    change ∀ᶠ t : ℝ in 𝓝[>] 0, verticalDerivs i _ (polyChart D.B D.P.e D.p (t,0))=0 at output
    rw [eq] at output
    have zero : C=ᶠ[𝓝 0] (fun _=>0) := by
      apply analytic_germ_of_right hC analyticAt_const
      filter_upwards [output,trace,self_mem_nhdsWithin] with t ho ht hp
      rw [ho,mul_zero] at ht
      exact (mul_eq_zero.mp ht.symm).resolve_left (pow_ne_zero _ (ne_of_gt hp))
    rw [zero.eq_of_nhds,jets] at c0
    exact (mul_eq_zero.mp c0.symm).resolve_left (by exact_mod_cast Nat.factorial_ne_zero i)
  have lc : q.coeff m≠0 := by simpa [m] using (leadingCoeff_ne_zero.mpr T.nonzero)
  have km : k≤m := Nat.le_of_not_gt (fun lt => lc (low m lt))
  have top : iteratedDeriv m (fun x=>T.profile (0,x)) 0≠0 := by
    rw [jets]; exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero m) lc
  have dk : (derivative^[k]) q≠0 := by
    intro hz
    apply top
    rw [fac,Crossings.iterated_polynomial_eval,show m=(m-k)+k by omega,Function.iterate_add_apply,hz]
    simp
  refine ⟨low,km,dk,?_⟩
  have hd : m<d := T.degree.trans_lt hL
  have domain : e*(d-1)+m*δ≤T.weight := by
    apply Nat.le_of_not_gt
    intro hearly
    let B := shiftedHeight b (fun _=>0) δ
    have cen (t) : centerPoint e B t=polyChart (centerHeight b e) e (e+δ) (t,0) :=
      shiftedHeight_point e δ (Nat.sub_pos_of_lt hep) b (fun _=>0) t
    change ∀ᶠ z : ℝ×ℝ in 𝓝 (0,0), 0<z.1 → AnalyticAt ℝ (characteristicY v w (kernel v T.waves)) (polyChart (centerHeight b e) e D.p z) at regular
    rw [←eqp] at car regular
    apply top
    exact below_domain_derivative_zero hd D.P.positive le_rfl (by rwa [trace_domain hd]) v w hv
      (shiftedHeight_analytic (centerTail_analytic _ _ _) analyticAt_const _) analyticAt_const rfl
      (Eventually.of_forall cen) T.amplitudes T.waves T.analytic T.shape (T.measured 0).1 car regular
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right δ km) _).trans domain

end MixedLoewner.PuiseuxSheets.MeasuredChart
