import MixedLoewner.HomogeneousAngularAction
import MixedLoewner.AngularGlobalFunctions

/-! # The positive angular recurrence on each oriented physical chart

A fixed oriented chart has a single analytic sequence from the normalized
mixed derivative to the original homogeneous input. The construction works
for all slopes of that chart, including real characteristic slopes. -/
noncomputable section
open Complex Polynomial Filter
open scoped Topology BigOperators
namespace MixedLoewner.SlopeOperator
open Analytic AngularSubresultant

private theorem analyticEval (P : ℝ[X]) (x : ℝ) : AnalyticAt ℝ P.eval x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.fun_add hq
  | monomial n a => simpa only [eval_monomial] using
      (analyticAt_const (𝕜:=ℝ) (v:=a) (x:=x)).fun_mul (analyticAt_id.pow n)

private theorem chartRegular {θ : ℝ} (hc : Real.cos θ≠0) :
    AnalyticAt ℝ speed θ ∧ AnalyticAt ℝ Real.tan θ := by
  refine ⟨analyticAt_const.div (Real.contDiff_cos.contDiffAt.analyticAt.pow 2) (pow_ne_zero 2 hc),?_⟩
  rw [show Real.tan=Real.sin/Real.cos from funext Real.tan_eq_sin_div_cos]
  exact Real.contDiff_sin.contDiffAt.analyticAt.div Real.contDiff_cos.contDiffAt.analyticAt hc

private theorem gauge_terminal {G f a : ℝ→ℝ} {θ : ℝ} (hc : Real.cos θ≠0)
    (hf : AnalyticAt ℝ f (Real.tan θ)) (he : G = deriv f + a*f) (M : ℕ) :
    gauge M 1 G =ᶠ[𝓝 θ] deriv (gauge M 0 f) + gaugeAlpha M 0 a * gauge M 0 f := by
  let C := fun z : ℝ => Real.cos z^M
  have same : gauge M 0 f = fun z => C z*f (Real.tan z) := by funext z; simp [gauge,C]
  have ht := (Real.hasDerivAt_tan hc).continuousAt.tendsto
  filter_upwards [Real.continuous_cos.continuousAt.tendsto.eventually_ne hc,
    ht.eventually hf.eventually_analyticAt] with t hcos hft
  have hdC : HasDerivAt C (-(M:ℝ)*Real.tan t*C t) t := by
    cases M with
    | zero => simpa [C] using hasDerivAt_const t (1:ℝ)
    | succ M =>
      convert (Real.hasDerivAt_cos t).pow (M+1) using 1
      simp [C,Real.tan_eq_sin_div_cos,pow_succ]
      field_simp
      ring
  have hd := (hdC.mul (hft.differentiableAt.hasDerivAt.comp t (Real.hasDerivAt_tan hcos))).deriv
  change gauge M 1 G t=deriv (gauge M 0 f) t+gaugeAlpha M 0 a t*gauge M 0 f t
  simp only [Function.comp_apply] at hd
  rw [same,hd,he]
  simp only [gauge,gaugeAlpha,Pi.add_apply,Pi.mul_apply,pow_one,Nat.cast_zero,mul_zero,sub_zero]
  change speed t*C t*(deriv f _+_)=_+C t*(deriv f _*speed t)+_
  ring

theorem unit_input {M : ℕ} (P : ContinuousMultilinearMap ℝ (fun _ : Fin M => ℂ) ℝ)
    (u : ℂ) {θ : ℝ} (hc : Real.cos θ≠0) :
    (gauge M 0 (inputSlope P u).eval θ : ℂ)=inputDiagonal P (u*angle θ) := by
  rw [inputSlope_chart P u (z:=angle θ) hc,homogeneous]
  have hs : ycoord (angle θ)/xcoord (angle θ)=(Real.tan θ:ℝ) := by
    change (Real.sin θ:ℂ)/(Real.cos θ:ℂ)=_
    rw [Real.tan_eq_sin_div_cos]; push_cast; rfl
  have he : ((inputSlope P u).map ofRealHom).eval (Real.tan θ:ℂ)=((inputSlope P u).eval (Real.tan θ):ℝ) :=
    (eval_map ofRealHom _).trans (Polynomial.eval₂_hom _ _)
  rw [hs,he]; simp [gauge,xcoord,angle]

/-- All recurrence levels on a single rotated chart, whose last index is an
order-zero operator. The chart domain is the open set where cos θ ≠ 0. -/
structure AngularProfiles (b : ℂ) (bs : List ℂ) (u : ℂ) (U : ℂ → ℂ) where
  F : ℕ → ℝ → ℝ
  a : ℕ → ℝ → ℝ
  r : ℕ → ℝ → ℝ
  K : ℝ → ℝ
  physical : ∀ θ, Real.cos θ≠0 → mixed (b::bs) U (u*angle θ)/angularPrincipal (b::bs) (u*angle θ) =
    (F 0 θ:ℂ)+I*(K θ:ℂ)*(F 1 θ:ℂ)
  last : ∀ θ, Real.cos θ≠0 → (F (bs.length+1) θ:ℂ)=U (u*angle θ)
  regular : ∀ j≤bs.length+1, ∀ θ, Real.cos θ≠0 → AnalyticAt ℝ (F j) θ
  along : ∀ j≤bs.length, ∀ θ, Real.cos θ≠0 → AnalyticAt ℝ (a j) θ
  positive : ∀ j<bs.length, ∀ θ, Real.cos θ≠0 → AnalyticAt ℝ (r j) θ ∧ 0<r j θ
  angularSpeed : ∀ θ, Real.cos θ≠0 → AnalyticAt ℝ K θ ∧ 0<K θ
  recurrence : ∀ j<bs.length, ∀ θ, Real.cos θ≠0 →
    F j =ᶠ[𝓝 θ] deriv (F (j+1)) + a j*F (j+1) - r j*F (j+2)
  terminal : ∀ θ, Real.cos θ≠0 →
    F bs.length =ᶠ[𝓝 θ] deriv (F (bs.length+1)) + a bs.length*F (bs.length+1)

theorem homogeneous_angular_chain (b : ℂ) (bs : List ℂ) (hb : ∀ a∈b::bs, ‖a‖<1)
    (m : ℕ) (hm : bs.length≤m)
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin (m+(b::bs).length) => ℂ) ℝ)
    (u : ℂ) (hu : ‖u‖=1) : Nonempty (AngularProfiles b bs u (inputDiagonal P)) := by
  let d := bs.length
  let D := (rotateFactors u bs).length
  let M := m+(b::bs).length
  let α := physicalShifts (rotateFactors u (b::bs))
  let G := (inputSlope P u).eval
  have hD : D=d := by simp [D,d,rotateFactors]
  have hr := rotateFactors_admissible u hu _ hb
  have ha (i : Fin (D+1)) : 0<(α i).im := shift_pos (hr _ (List.get_mem _ _))
  have hn : D+1≤m+1 := by dsimp [d] at hD; omega
  let h := stable_chain_rows (m+1) hn α ha
  obtain ⟨T⟩ := global_chain_functions (stable_global_positive_chain (m+1) hn α ha)
    (h 0).headP (h 0).headQ (fun t => (h t).regularP) (fun t => (h t).regularQ)
    (h 0).boundQ (fun t => analyticEval (inputSlope P u) t)
  let F := fun j => gauge M (d+1-j) (T.F j)
  let A := fun j => gaugeAlpha M (d-j) (T.a j)
  let R := fun j => gaugeRemainder (T.r j)
  let K := fun θ => speed θ*kappa (m+1) α (Real.tan θ)
  have hfirst : T.F 0=applyRow (d+1) (principalRow (m+1) α) G := by simpa only [hD] using T.first
  have hsecond : T.F 1=applyRow d (complementaryRow (m+1) α) G := by simpa only [hD] using T.second
  have hlast : T.F (d+1)=G := by simpa only [hD] using T.last
  refine ⟨⟨F,A,R,K,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro θ hc
    simpa only [F,Nat.sub_zero,Nat.add_sub_cancel,hfirst,hsecond] using
      (homogeneous_angular_action b bs hb m P u hu θ hc).2
  · intro θ hc
    change (gauge M (d+1-(d+1)) (T.F (d+1)) θ:ℂ)=_
    rw [Nat.sub_self,hlast]; exact unit_input P u hc
  · intro j hj θ hc
    exact gauge_analytic hc (T.regular j (by change j≤d+1 at hj; omega) _) _ _
  · intro j hj θ hc
    have hc' := chartRegular hc
    exact (analyticAt_const.mul hc'.2).add (hc'.1.mul ((T.along j (by change j≤d at hj; omega) _).comp hc'.2))
  · intro j hj θ hc
    have hq := T.positive j (by change j<d at hj; omega) (Real.tan θ)
    have hc' := chartRegular hc
    exact ⟨(hc'.1.pow 2).mul (hq.1.comp hc'.2), gauge_remainder_positive hc hq.2⟩
  · intro θ hc
    have hc' := chartRegular hc
    let Y := (realSymbol α).eval
    let X := (companionSymbol α).eval
    have hy : AnalyticAt ℝ Y (Real.tan θ) := analyticEval _ _
    have hx : AnalyticAt ℝ X (Real.tan θ) := analyticEval _ _
    have hp := stable_wronskian_pos (by omega : 0<D+1) α ha (Real.tan θ)
    have hnrm : principalNorm Y X (Real.tan θ)≠0 := by
      intro hz
      change Y _^2+X _^2=0 at hz
      have hy0 : Y (Real.tan θ)=0 := by nlinarith [sq_nonneg (X (Real.tan θ))]
      have hx0 : X (Real.tan θ)=0 := by nlinarith [sq_nonneg (Y (Real.tan θ))]
      change 0<Y _*deriv X _-X _*deriv Y _ at hp
      simp [hy0,hx0] at hp
    have hkap : AnalyticAt ℝ (kappa (m+1) α) (Real.tan θ) :=
      (analyticAt_const.mul ((hy.mul hx.deriv).sub (hx.mul hy.deriv))).div
        ((hy.pow 2).add (hx.pow 2)) hnrm
    exact ⟨hc'.1.mul (hkap.comp hc'.2),(homogeneous_angular_action b bs hb m P u hu θ hc).1⟩
  · intro j hj θ hc
    change j<d at hj
    let q := d-(j+1)
    have eqn : T.F j =ᶠ[𝓝 (Real.tan θ)] deriv (T.F (j+1)) + T.a j*T.F (j+1) - T.r j*T.F (j+2) := by
      rw [T.recurrence j (by omega)]
    have ht := gauge_division hc (T.regular (j+1) (by omega) _) eqn M q
    have h1 : d+1-j=q+2 := by dsimp [q]; omega
    have h2 : d+1-(j+1)=q+1 := by dsimp [q]; omega
    have h3 : d+1-(j+2)=q := by dsimp [q]; omega
    have h4 : d-j=q+1 := by dsimp [q]; omega
    simpa only [F,A,R,h1,h2,h3,h4] using ht
  · intro θ hc
    have ht : T.F d = deriv G + T.a d*G := by simpa only [hD] using T.terminal
    have ht' := gauge_terminal hc (analyticEval (inputSlope P u) _) ht M
    change gauge M (d+1-d) (T.F d) =ᶠ[𝓝 θ] deriv (gauge M (d+1-(d+1)) (T.F (d+1))) +
      gaugeAlpha M (d-d) (T.a d)*gauge M (d+1-(d+1)) (T.F (d+1))
    simpa only [Nat.add_sub_cancel_left,Nat.sub_self,hlast] using ht'

end MixedLoewner.SlopeOperator
