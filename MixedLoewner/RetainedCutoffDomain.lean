import MixedLoewner.RetainedCutoffWitness
import MixedLoewner.LowRankRestriction
import MixedLoewner.BelowDomain
import MixedLoewner.CutoffReadingDomain

/-! # Admissible weights of retained cutoff faces

At normalization `d+R`, companion weight is at least `e*R+s*(p-e)`.
This replaces the old floor `e*(d-1)` while preserving the true input
and output differential orders.
-/
noncomputable section
open Complex Polynomial Filter Set
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
open Characteristic
theorem below_domain_derivative_zero_lowRank {d r e δ ω k : ℕ} (hr : r<d) (he : 0<e) (hk : e*(d+r) ≤ k)
    (early : ω < (e+δ)*r+(k-e*(d+r)))
    (v w : Fin d → ℝ) (hv : Function.Injective v) {a : ℝ} {b B path : ℝ → ℝ}
    (hB : AnalyticAt ℝ B 0) (hp : AnalyticAt ℝ path 0) (p0 : path 0=a)
    (center : ∀ᶠ t in 𝓝[>] (0:ℝ), centerPoint e B t = polyChart b e (e+δ) (t,path t))
    (V φ : Fin d → ℝ → ℝ) (hV : ∀ i, AnalyticAt ℝ (V i) 0)
    (shape : ∀ i x, φ i x = (x^(e:ℝ)⁻¹)^k*V i (x^(e:ℝ)⁻¹))
    {Q : ℝ × ℝ → ℝ} (hQ : AnalyticAt ℝ Q (0,a))
    (car : Carries b e (e+δ) ω a (characteristicY v w (kernel v φ)) Q)
    (reg : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,a), 0<z.1 → AnalyticAt ℝ (characteristicY v w (kernel v φ)) (polyChart b e (e+δ) z)) :
    iteratedDeriv r (fun x => Q (0,x)) a = 0 := by
  obtain ⟨C,hC,val,measure⟩ := carried_descendant_trace hp p0 hQ car reg r
  obtain ⟨U,hU,_,rows⟩ := kernel_at_new_center_with_pull_at_rank hr he v w hv k hk hB V φ hV shape
  let N := (e+δ)*r+(k-e*(d+r))
  let R := nextOutput v w r e ((k:ℝ)/e) (fun i => centerMultiplier e (v i) B) U
  have hR : AnalyticAt ℝ R 0 := by
    unfold R nextOutput
    apply Finset.analyticAt_sum
    intro i _
    exact (analyticAt_const.mul (normalizedIterate_analytic (centerMultiplier_analytic hB _ _).1 (hU i).1 _ _ _)).mul analyticAt_const
  have factor : C =ᶠ[𝓝 0] fun t => t^(N-ω)*R t := by
    apply analytic_germ_of_right hC ((analyticAt_id.pow _).mul hR)
    filter_upwards [rows,measure,center,self_mem_nhdsWithin] with t hs hm hc ht
    rw [← hc,hs.2,← mul_assoc,← pow_add] at hm
    apply mul_left_cancel₀ (pow_ne_zero ω (ne_of_gt ht))
    change t^ω*C t = t^ω*(t^(N-ω)*R t)
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (show ω ≤ N from early.le)]
    exact hm.symm
  rw [← val,factor.eq_of_nhds,zero_pow (show N-ω ≠ 0 by exact (Nat.sub_pos_of_lt early).ne'),zero_mul]

end MixedLoewner.RamifiedTrace

namespace MixedLoewner.PuiseuxSheets.MeasuredChart
open Characteristic RamifiedTrace

theorem retained_trace_domain {r R d : ℕ} (hr : r≤R) (e δ : ℕ) :
    (e+δ)*r+(e*(d+R)-e*(d+r)) = e*R+r*δ := by
  have hmul := Nat.mul_le_mul_left e hr
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.add_sub_add_left,Nat.mul_comm δ r]
  omega

theorem RetainedCutoffFit.normalized_domain {d R k L : ℕ} {sg : Bool} {D : MeasuredChart}
    {v w : Fin d→ℝ} {U : ℂ→ℝ} (T : RetainedCutoffFit R v w U D k L sg) (hv : Function.Injective v)
    (hR : R<d) (hL : L<R) (hep : D.P.e<D.p) (tan : ∀ i≤D.P.e, D.b i=0) :
    (∀ i<k, T.polynomial.coeff i=0) ∧ k≤T.polynomial.natDegree ∧
    (derivative^[k]) T.polynomial≠0 ∧ D.P.e*(R)+k*(D.p-D.P.e)≤T.weight := by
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
  have hm : m<R := T.degree.trans_lt hL
  have hd : m<d := hm.trans hR
  have domain : e*(R)+m*δ≤T.weight := by
    apply Nat.le_of_not_gt
    intro hearly
    let B := shiftedHeight b (fun _=>0) δ
    have cen (t) : centerPoint e B t=polyChart (centerHeight b e) e (e+δ) (t,0) :=
      shiftedHeight_point e δ (Nat.sub_pos_of_lt hep) b (fun _=>0) t
    change ∀ᶠ z : ℝ×ℝ in 𝓝 (0,0), 0<z.1 → AnalyticAt ℝ (characteristicY v w (kernel v T.waves)) (polyChart (centerHeight b e) e D.p z) at regular
    rw [←eqp] at car regular
    apply top
    exact below_domain_derivative_zero_lowRank hd D.P.positive (Nat.mul_le_mul_left e (Nat.add_le_add_left hm.le d)) (by rwa [retained_trace_domain hm.le]) v w hv
      (shiftedHeight_analytic (centerTail_analytic _ _ _) analyticAt_const _) analyticAt_const rfl
      (Eventually.of_forall cen) T.amplitudes T.waves T.analytic T.shape (T.measured 0).1 car regular
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right δ km) _).trans domain

end MixedLoewner.PuiseuxSheets.MeasuredChart
