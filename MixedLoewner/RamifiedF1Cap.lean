import MixedLoewner.PhysicalFirstComparison
import MixedLoewner.AngularRecenter
import MixedLoewner.OrderedPolynomialSites
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # Real Rolle bounds for a convergent angular profile

A nonzero polynomial on the ramification divisor controls the number of
real zeros of nearby slices on any fixed compact interval. Joint real
analyticity transfers the nonvanishing top angular derivative uniformly.
-/
noncomputable section
open Polynomial Set Filter MixedLoewner.RamifiedTrace
open scoped Topology
namespace MixedLoewner.Crossings

theorem iterated_polynomial_eval (Q : ℝ[X]) (j : ℕ) :
    iteratedDeriv j Q.eval = (Polynomial.derivative^[j] Q).eval := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply']
    funext x
    exact Polynomial.deriv _

theorem top_angular_nonzero (Q : ℝ[X]) (hQ : Q ≠ 0) (v : ℝ) :
    iteratedDeriv Q.natDegree Q.eval v ≠ 0 := by
  rw [iterated_polynomial_eval]
  have hdeg : (Polynomial.derivative^[Q.natDegree] Q).natDegree ≤ 0 :=
    (natDegree_iterate_derivative Q Q.natDegree).trans (by simp)
  have hconstant := eq_C_of_natDegree_le_zero hdeg
  change (Polynomial.derivative^[Q.natDegree] Q).eval v ≠ 0
  rw [hconstant,eval_C,coeff_iterate_derivative]
  simp only [zero_add,Nat.descFactorial_self,nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (leadingCoeff_ne_zero.mpr hQ)

theorem angular_slice_uniform {l r : ℝ} {G : ℝ × ℝ → ℝ}
    (hG : ∀ v ∈ Icc l r, AnalyticAt ℝ G (0,v)) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ v ∈ Icc l r, AnalyticAt ℝ G (t,v) :=
  isCompact_Icc.eventually_forall_of_forall_eventually (fun v hv => (hG v hv).eventually_analyticAt)

theorem zeroCap_of_ramified_profile {l r : ℝ} {G : ℝ × ℝ → ℝ} (Q : ℝ[X]) (hQ : Q ≠ 0)
    (hG : ∀ v ∈ Icc l r, AnalyticAt ℝ G (0,v))
    (h0 : ∀ v ∈ Icc l r, (fun w => G (0,w)) =ᶠ[𝓝 v] Q.eval) :
    ∀ᶠ t : ℝ in 𝓝 0, ZeroCap (fun v => G (t,v)) l r Q.natDegree := by
  let k := Q.natDegree
  have near (v : ℝ) (hv : v ∈ Icc l r) :
      ∀ᶠ p : ℝ × ℝ in 𝓝 (0,v), angularDerivative G k p ≠ 0 := by
    apply (angularDerivative_analytic (hG v hv) k).continuousAt.eventually_ne
    rw [angularDerivative_slice (hG v hv) k,(h0 v hv).iteratedDeriv_eq k]
    exact top_angular_nonzero Q hQ v
  have uniform : ∀ᶠ t : ℝ in 𝓝 0, ∀ v ∈ Icc l r, angularDerivative G k (t,v) ≠ 0 :=
    isCompact_Icc.eventually_forall_of_forall_eventually near
  filter_upwards [uniform,angular_slice_uniform hG] with t htop hA
  apply zeroCap_of_rolle
  · intro j _ v hv
    have ha : AnalyticAt ℝ (fun w => G (t,w)) v := (hA v hv).comp (analyticAt_const.prod analyticAt_id)
    rw [iteratedDeriv_eq_iterate]
    exact (ha.iterated_deriv j).continuousAt.continuousWithinAt
  · intro v hv
    rw [←angularDerivative_slice (hA v hv) k]
    exact htop v hv

theorem profile_endpoint {G : ℝ × ℝ → ℝ} {r q : ℝ} (hG : ContinuousAt G (0,r))
    (he : G (0,r) = q) (hn : q ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < G (t,r)*q := by
  have hc : ContinuousAt (fun t : ℝ => G (t,r)*q) 0 :=
    (hG.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl).mul continuousAt_const
  apply continuousAt_const.eventually_lt hc
  simpa [he] using mul_self_pos.mpr hn

def physicalPair (H Z : ℝ × ℝ → ℝ) (t x : ℝ) : ℂ := ⟨H (t,x),Z (t,x)⟩

theorem physicalPair_analytic {H Z : ℝ × ℝ → ℝ} {t x : ℝ}
    (hH : AnalyticAt ℝ H (t,x)) (hZ : AnalyticAt ℝ Z (t,x)) :
    AnalyticAt ℝ (physicalPair H Z t) x := by
  have h : AnalyticAt ℝ (fun w : ℝ => (t,w)) x := analyticAt_const.prod analyticAt_id
  have h₁ := Complex.ofRealCLM.analyticAt (H (t,x)) |>.comp_of_eq (hH.comp_of_eq h rfl) rfl
  have h₂ := Complex.ofRealCLM.analyticAt (Z (t,x)) |>.comp_of_eq (hZ.comp_of_eq h rfl) rfl
  exact ((h₁.add (h₂.mul (analyticAt_const (v := Complex.I)))).congr (Eventually.of_forall (fun w => by
    simp [physicalPair, Complex.ext_iff])))

private theorem same_sign_trans {a b c : ℝ} (hab : 0<a*b) (hbc : 0<b*c) : 0<a*c := by
  rcases mul_pos_iff.mp hab with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rcases mul_pos_iff.mp hbc with ⟨hb',hc⟩|⟨hb',hc⟩
  · exact mul_pos ha hc
  · linarith
  · linarith
  · exact mul_pos_of_neg_of_neg ha hc

/-- Strictly dominant F1. The real-zero count and the finite set of projection
zeros both come from the analytic profiles. Equality forces the exterior
projection to have the sign of the limiting polynomial at the right endpoint. -/
theorem dominant_profile_charge {H Z : ℝ × ℝ → ℝ} {l r : ℝ} (hl : l ≤ r) (Q : ℝ[X]) (hQ : Q ≠ 0)
    (hH : ∀ w ∈ Icc l r, AnalyticAt ℝ H (0,w)) (hZ : ∀ w ∈ Icc l r, AnalyticAt ℝ Z (0,w))
    (h0 : ∀ v ∈ Icc l r, (fun w => Z (0,w)) =ᶠ[𝓝 v] Q.eval)
    (hL : H (0,l) ≠ 0) (hR : H (0,r) ≠ 0) (hq : Q.eval r ≠ 0)
    (hn : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ Icc l r, physicalPair H Z t x ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ S : Finset ℝ,
      (∀ x, x ∈ S ↔ x ∈ Ioo l r ∧ H (t,x)=0) ∧
      let D := ∑ x ∈ S, crossingCharge (physicalPair H Z t) x
      D ≤ (Q.natDegree:ℤ)+1 ∧ (D=(Q.natDegree:ℤ)+1 → 0 < H (t,r)*Q.eval r) := by
  have hlim := zeroCap_of_ramified_profile Q hQ hZ h0
  have he := profile_endpoint (hZ r (right_mem_Icc.mpr hl)).continuousAt (h0 r (right_mem_Icc.mpr hl)).eq_of_nhds hq
  have hL' := profile_endpoint (hH l (left_mem_Icc.mpr hl)).continuousAt rfl hL
  have hR' := profile_endpoint (hH r (right_mem_Icc.mpr hl)).continuousAt rfl hR
  filter_upwards [hn,nhdsWithin_le_nhds hlim,nhdsWithin_le_nhds he,nhdsWithin_le_nhds hL',
    nhdsWithin_le_nhds hR',nhdsWithin_le_nhds (angular_slice_uniform hH),nhdsWithin_le_nhds (angular_slice_uniform hZ)]
    with t ht hcap hend hl' hr' hHt hZt
  have ha : AnalyticOnNhd ℝ (physicalPair H Z t) (Icc l r) :=
    fun x hx => physicalPair_analytic (hHt x hx) (hZt x hx)
  have L : H (t,l) ≠ 0 := left_ne_zero_of_mul (ne_of_gt hl')
  have R : H (t,r) ≠ 0 := left_ne_zero_of_mul (ne_of_gt hr')
  obtain ⟨S,hs⟩ := Analytic.real_analytic_projection_zeros hl ha R
  have hh := strict_physical_comparison S hl ha.continuousOn ht L R hs hcap
    (left_ne_zero_of_mul (ne_of_gt hend))
  exact ⟨S,hs,hh.1,fun hd => same_sign_trans (hh.2 hd) hend⟩

/-- Tied F1 with nonconstant drift Q. The residual is constructed by angular
differentiation. Its entire boundary profile is Q′, so its physical zeros,
the finite H-zero set and the variation bound are all derived. -/
theorem tied_profile_charge {H Z : ℝ × ℝ → ℝ} {l r : ℝ} (hl : l ≤ r)
    (Q : ℝ[X]) (hQ : 0 < Q.natDegree) {a : ℝ} (ha : 0<a) (J : ℝ → ℝ)
    (hH : ∀ w ∈ Icc l r, AnalyticAt ℝ H (0,w)) (hZ : ∀ w ∈ Icc l r, AnalyticAt ℝ Z (0,w))
    (hJ : ∀ w ∈ Icc l r, AnalyticAt ℝ J w)
    (hJP : ∀ v ∈ Icc l r, deriv J =ᶠ[𝓝 v] (fun w => H (0,w)))
    (h0 : ∀ v ∈ Icc l r, (fun w => Z (0,w)) =ᶠ[𝓝 v] (fun w => a*J w + Q.eval w))
    (hL : H (0,l) ≠ 0) (hR : H (0,r) ≠ 0) (hq : Q.derivative.eval r ≠ 0)
    (hn : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ Icc l r, physicalPair H Z t x ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ S : Finset ℝ,
      (∀ x, x ∈ S ↔ x ∈ Ioo l r ∧ H (t,x)=0) ∧
      let D := ∑ x ∈ S, crossingCharge (physicalPair H Z t) x
      D ≤ (Q.natDegree:ℤ)+1 ∧ (D=(Q.natDegree:ℤ)+1 → 0 < H (t,r)*Q.derivative.eval r) := by
  let E (u : ℝ × ℝ) := angularDerivative Z 1 u - a*H u
  have hE (v : ℝ) (hv : v ∈ Icc l r) : AnalyticAt ℝ E (0,v) :=
    (angularDerivative_analytic (hZ v hv) 1).sub (analyticAt_const.mul (hH v hv))
  have reading (t v : ℝ) (ht : AnalyticAt ℝ Z (t,v)) :
      E (t,v) = deriv (fun w => Z (t,w)) v - a*H (t,v) := by
    simp [E,angularDerivative_slice ht]
  have hb (v : ℝ) (hv : v ∈ Icc l r) : (fun w => E (0,w)) =ᶠ[𝓝 v] Q.derivative.eval := by
    have hz := (continuousAt_const.prodMk (continuousAt_id (x := v))).tendsto.eventually (hZ v hv).eventually_analyticAt
    filter_upwards [hz,(hJ v hv).eventually_analyticAt,eventually_eventually_nhds.mpr (h0 v hv),hJP v hv]
      with w hw hj hz hp
    have hder := ((hj.differentiableAt.hasDerivAt.const_mul a).add (Q.hasDerivAt w)).deriv
    have hz' : (fun x => Z (0,x)) =ᶠ[𝓝 w] (fun x => a*J x+Q.eval x) := hz
    rw [reading 0 w hw,hz'.deriv_eq,hder,hp]
    ring
  have Qn : Q.derivative ≠ 0 := by intro hh; simp [hh] at hq
  have limE := zeroCap_of_ramified_profile Q.derivative Qn hE hb
  have he := profile_endpoint (hE r (right_mem_Icc.mpr hl)).continuousAt (hb r (right_mem_Icc.mpr hl)).eq_of_nhds hq
  have hL' := profile_endpoint (hH l (left_mem_Icc.mpr hl)).continuousAt rfl hL
  have hR' := profile_endpoint (hH r (right_mem_Icc.mpr hl)).continuousAt rfl hR
  filter_upwards [hn,nhdsWithin_le_nhds limE,nhdsWithin_le_nhds he,nhdsWithin_le_nhds hL',
    nhdsWithin_le_nhds hR',nhdsWithin_le_nhds (angular_slice_uniform hH),nhdsWithin_le_nhds (angular_slice_uniform hZ),
    nhdsWithin_le_nhds (angular_slice_uniform hE)] with t ht hcap hend hl' hr' hHt hZt hEt
  have hA : AnalyticOnNhd ℝ (physicalPair H Z t) (Icc l r) :=
    fun x hx => physicalPair_analytic (hHt x hx) (hZt x hx)
  have L : H (t,l) ≠ 0 := left_ne_zero_of_mul (ne_of_gt hl')
  have R : H (t,r) ≠ 0 := left_ne_zero_of_mul (ne_of_gt hr')
  obtain ⟨S,hs⟩ := Analytic.real_analytic_projection_zeros hl hA R
  have Ed : ContinuousOn (fun x => E (t,x)) (Icc l r) := fun x hx =>
    ((hEt x hx).continuousAt.comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl).continuousWithinAt
  have Zd (x : ℝ) (hx : x ∈ Ioo l r) : DifferentiableAt ℝ (fun y => Z (t,y)) x :=
    ((hZt x (Ioo_subset_Icc_self hx)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
  have hh := tied_physical_comparison (f := physicalPair H Z t) S hl hA.continuousOn ht L R hs ha Zd
    (fun x => E (t,x)) (fun x hx => reading t x (hZt x (Ioo_subset_Icc_self hx))) Ed hcap
    (left_ne_zero_of_mul (ne_of_gt hend))
  have hdeg := (PolynomialSites.derivative_degree_lc hQ).1
  have hc : (Q.derivative.natDegree:ℤ)+2 = (Q.natDegree:ℤ)+1 := by omega
  rw [hc] at hh
  exact ⟨S,hs,hh.1,fun hd => same_sign_trans (hh.2 hd) hend⟩

end MixedLoewner.Crossings
