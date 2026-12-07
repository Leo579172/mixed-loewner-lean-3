import MixedLoewner.TerminalReadings
import MixedLoewner.RamifiedF1Cap
import MixedLoewner.DescendantRaw

/-! # Taylor cancellation for an inherited companion on a finer chart

Only the first `r` angular jets have to match. The remaining balanced
correction has the extra factor `t^(δ*r)`, so the original coarse weight is
preserved after taking the rank-`r` Taylor remainder.
-/
noncomputable section
open Filter Set Complex Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
open MixedLoewner.Characteristic

/-- The angular Taylor polynomial, with analytic radial coefficients. -/
def angularTaylor (Q : ℝ × ℝ → ℝ) (r : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∑ j ∈ Finset.range r, (angularDerivative Q j (p.1,0)/(j.factorial:ℝ))*p.2^j

theorem angularTaylor_analytic {Q : ℝ × ℝ → ℝ} (hQ : AnalyticAt ℝ Q (0,0))
    (r : ℕ) : AnalyticAt ℝ (angularTaylor Q r) (0,0) := by
  apply Finset.analyticAt_sum
  intro j hj
  have ha : AnalyticAt ℝ (fun p : ℝ × ℝ => angularDerivative Q j (p.1,0)) (0,0) :=
    (angularDerivative_analytic hQ j).comp_of_eq
      (analyticAt_fst.prod (analyticAt_const (v:=(0:ℝ)))) rfl
  simpa only [div_eq_mul_inv] using (ha.mul analyticAt_const).mul (analyticAt_snd.pow j)

private theorem angularTaylor_slice_jet (Q : ℝ × ℝ → ℝ) (r j : ℕ)
    (hj : j<r) (t : ℝ) :
    iteratedDeriv j (fun u => angularTaylor Q r (t,u)) 0 = angularDerivative Q j (t,0) := by
  let P : ℝ[X] := ∑ i ∈ Finset.range r,
    monomial i (angularDerivative Q i (t,0)/(i.factorial:ℝ))
  have val : (fun u => angularTaylor Q r (t,u)) = P.eval := by
    funext u
    simp only [angularTaylor,P,eval_finset_sum,eval_monomial]
  rw [val,MixedLoewner.Crossings.iterated_polynomial_eval]
  change ((derivative^[j]) P).eval 0 = _
  rw [←coeff_zero_eq_eval_zero,coeff_iterate_derivative]
  have coeff : P.coeff j = angularDerivative Q j (t,0)/(j.factorial:ℝ) := by
    simp [P,coeff_sum,coeff_monomial,Finset.mem_range.mpr hj]
  simp only [zero_add,Nat.descFactorial_self,nsmul_eq_mul,coeff]
  field_simp

/-- Finite Taylor subtraction has a jointly analytic angular remainder.
The coefficients are the actual angular derivatives, not chosen witnesses. -/
theorem angular_taylor_remainder {Q : ℝ × ℝ → ℝ} (hQ : AnalyticAt ℝ Q (0,0))
    (r : ℕ) : ∃ J : ℝ × ℝ → ℝ, AnalyticAt ℝ J (0,0) ∧
      ∀ᶠ p in 𝓝 ((0,0):ℝ × ℝ), Q p = angularTaylor Q r p + p.2^r*J p := by
  let R := fun p => Q p-angularTaylor Q r p
  have hT := angularTaylor_analytic hQ r
  have hR : AnalyticAt ℝ R (0,0) := hQ.sub hT
  have jets (j : ℕ) (hj : j<r) : ∀ᶠ t in 𝓝[>] (0:ℝ), angularDerivative R j (t,0)=0 := by
    have line : ContinuousAt (fun t : ℝ => (t,(0:ℝ))) 0 :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [nhdsWithin_le_nhds (line.tendsto.eventually hQ.eventually_analyticAt),
      nhdsWithin_le_nhds (line.tendsto.eventually hT.eventually_analyticAt)] with t hq ht
    change angularDerivative (Q-angularTaylor Q r) j (t,0)=0
    rw [angularDerivative_slice (hq.sub ht) j]
    change iteratedDeriv j ((fun u => Q (t,u))-(fun u => angularTaylor Q r (t,u))) 0=0
    have hqs : AnalyticAt ℝ (fun u => Q (t,u)) 0 :=
      hq.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hts : AnalyticAt ℝ (fun u => angularTaylor Q r (t,u)) 0 :=
      ht.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    rw [iteratedDeriv_sub hqs.contDiffAt hts.contDiffAt,
      angularTaylor_slice_jet Q r j hj t,←angularDerivative_slice hq j,sub_self]
  obtain ⟨J,hJ,_,eq⟩ := rank_division hR r jets
  refine ⟨J,hJ,eq.mono fun p hp => ?_⟩
  change Q p-angularTaylor Q r p=p.2^r*J p at hp
  linarith

/-- The analytic Taylor cancellation in §20. The coarse and balanced charts
share their lower physical jets. Subtracting their Taylor polynomials gives
a normalized analytic remainder at every strictly finer angle. -/
theorem inherited_taylor_cancellation {ω l δ η r : ℕ}
    (hδ : 0<δ) (hη : δ<η) (weight : ω≤l+δ*r)
    {Q W : ℝ × ℝ → ℝ} (hQ : AnalyticAt ℝ Q (0,0))
    (hW : AnalyticAt ℝ W (0,0))
    (jets : ∀ j<r, ∀ᶠ t in 𝓝[>] (0:ℝ),
      t^ω*angularDerivative Q j (t,0)=t^(l+δ*j)*angularDerivative W j (t,0)) :
    ∃ G : ℝ × ℝ → ℝ, ∀ a : ℝ, AnalyticAt ℝ G (0,a) ∧
      ∀ᶠ p in 𝓝 ((0,a):ℝ × ℝ), 0<p.1 →
        p.1^ω*Q (p.1,p.1^(η-δ)*p.2)-p.1^l*W (p.1,p.1^η*p.2) =
          p.1^(ω+r*(η-δ))*G p := by
  obtain ⟨J,hJ,eqJ⟩ := angular_taylor_remainder hQ r
  obtain ⟨K,hK,eqK⟩ := angular_taylor_remainder hW r
  let qmap := fun p : ℝ × ℝ => (p.1,p.1^(η-δ)*p.2)
  let wmap := fun p : ℝ × ℝ => (p.1,p.1^η*p.2)
  let G := fun p : ℝ × ℝ => p.2^r*(J (qmap p)-p.1^(l+δ*r-ω)*K (wmap p))
  have ejets : ∀ᶠ t in 𝓝 (0:ℝ), 0<t → ∀ j : Fin r,
      t^ω*angularDerivative Q j (t,0)=t^(l+δ*j)*angularDerivative W j (t,0) := by
    exact eventually_nhdsWithin_iff.mp (eventually_all.mpr fun j : Fin r => jets j j.isLt)
  refine ⟨G,fun a => ?_⟩
  have hqm : AnalyticAt ℝ qmap (0,a) :=
    analyticAt_fst.prod ((analyticAt_fst.pow _).mul analyticAt_snd)
  have hwm : AnalyticAt ℝ wmap (0,a) :=
    analyticAt_fst.prod ((analyticAt_fst.pow _).mul analyticAt_snd)
  have q0 : qmap (0,a)=(0,0) := by simp [qmap,zero_pow (Nat.sub_pos_of_lt hη).ne']
  have w0 : wmap (0,a)=(0,0) := by simp [wmap,zero_pow (hδ.trans hη).ne']
  refine ⟨(analyticAt_snd.pow r).mul ((hJ.comp_of_eq hqm q0).sub
    ((analyticAt_fst.pow _).mul (hK.comp_of_eq hwm w0))),?_⟩
  filter_upwards [hqm.continuousAt.tendsto.eventually (q0.symm ▸ eqJ),
    hwm.continuousAt.tendsto.eventually (w0.symm ▸ eqK),
    continuous_fst.continuousAt.tendsto.eventually ejets] with p hq hw hj hp
  have htaylor : p.1^ω*angularTaylor Q r (qmap p)=p.1^l*angularTaylor W r (wmap p) := by
    simp only [angularTaylor,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hjr
    have heq := hj hp ⟨j,Finset.mem_range.mp hjr⟩
    change p.1^ω*((angularDerivative Q j (p.1,0)/(j.factorial:ℝ))*(p.1^(η-δ)*p.2)^j) =
      p.1^l*((angularDerivative W j (p.1,0)/(j.factorial:ℝ))*(p.1^η*p.2)^j)
    have exp : l+δ*j+(η-δ)*j=l+η*j := by
      rw [Nat.add_assoc,←Nat.add_mul, Nat.add_sub_of_le hη.le]
    calc
      _ = (p.1^ω*angularDerivative Q j (p.1,0))*p.1^((η-δ)*j)*p.2^j/(j.factorial:ℝ) := by
        rw [mul_pow,←pow_mul]; ring
      _ = (p.1^(l+δ*j)*angularDerivative W j (p.1,0))*p.1^((η-δ)*j)*p.2^j/(j.factorial:ℝ) := by rw [heq]
      _ = p.1^(l+δ*j+(η-δ)*j)*angularDerivative W j (p.1,0)*p.2^j/(j.factorial:ℝ) := by
        rw [pow_add]; ring
      _ = _ := by rw [exp,pow_add,mul_pow,←pow_mul]; ring
  have exps : ω+r*(η-δ)+(l+δ*r-ω)=l+η*r := by
    have er : δ*r+(η-δ)*r=η*r := by rw [←Nat.add_mul,Nat.add_sub_of_le hη.le]
    rw [Nat.mul_comm r (η-δ)]
    omega
  change p.1^ω*Q (qmap p)-p.1^l*W (wmap p)=_
  rw [hq,hw,mul_add,mul_add,htaylor]
  change _=p.1^(ω+r*(η-δ))*(p.2^r*(J (qmap p)-p.1^(l+δ*r-ω)*K (wmap p)))
  have efirst : p.1^ω*(p.1^(η-δ))^r=p.1^(ω+r*(η-δ)) := by
    rw [←pow_mul,←pow_add,Nat.mul_comm (η-δ) r]
  have esecond : p.1^l*(p.1^η)^r=p.1^(ω+r*(η-δ))*p.1^(l+δ*r-ω) := by
    rw [←pow_mul,←pow_add,←pow_add,exps]
  simp only [qmap,wmap,mul_pow]
  linear_combination
    p.2^r*J (p.1,p.1^(η-δ)*p.2)*efirst -
    p.2^r*K (p.1,p.1^η*p.2)*esecond


/-- Physical form of the Taylor-remainder transport. `F` is measured on the
old coarse chart; `D` is the higher-normalized balanced correction. Agreement
of their first `r` vertical jets is enough to carry their difference on every
strictly finer chart with the inherited weight. -/
theorem inherited_field_taylor_transport {e ω l δ η r : ℕ}
    (hδ : 0<δ) (hη : δ<η) (weight : ω≤l+δ*r)
    {a : ℝ} {b path : ℝ → ℝ} (hp : AnalyticAt ℝ path 0) (pa : path 0=a)
    {F D : ℂ → ℝ} {Q W : ℝ × ℝ → ℝ}
    (hQ : AnalyticAt ℝ Q (0,a)) (hW : AnalyticAt ℝ W (0,0))
    (coarse : Carries (centerHeight b e) e (e+δ) ω a F Q)
    (balanced : Carries (centerHeight (shiftedHeight b path δ) e) e e l 0 D W)
    (regF : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,a), 0<p.1 →
      AnalyticAt ℝ F (polyChart (centerHeight b e) e (e+δ) p))
    (regD : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), 0<p.1 →
      AnalyticAt ℝ D (polyChart (centerHeight (shiftedHeight b path δ) e) e e p))
    (jets : ∀ j<r, ∀ᶠ t in 𝓝[>] (0:ℝ),
      Characteristic.verticalDerivs j F (centerPoint e (shiftedHeight b path δ) t)=
      Characteristic.verticalDerivs j D (centerPoint e (shiftedHeight b path δ) t)) :
    ∃ G : ℝ × ℝ → ℝ, ∀ u : ℝ, AnalyticAt ℝ G (0,u) ∧
      Carries (centerHeight (shiftedHeight b path δ) e) e (e+η)
        (ω+r*(η-δ)) u (F-D) G := by
  let B := shiftedHeight b path δ
  let move := fun p : ℝ × ℝ => (p.1,path p.1+p.2)
  let Q' := Q ∘ move
  have hm : AnalyticAt ℝ move (0,0) :=
    analyticAt_fst.prod ((hp.comp_of_eq analyticAt_fst rfl).add analyticAt_snd)
  have m0 : move (0,0)=(0,a) := by simp [move,pa]
  have hQ' : AnalyticAt ℝ Q' (0,0) := hQ.comp_of_eq hm m0
  have height (t : ℝ) : centerHeight B e t=centerHeight b e t+t^(e+δ)*path t := by
    dsimp [B,centerHeight,shiftedHeight]
    rw [mul_add,←mul_assoc,←pow_add,show e+1+(δ-1)=e+δ by omega]
  have chart (p : ℝ × ℝ) :
      polyChart (centerHeight B e) e (e+δ) p = polyChart (centerHeight b e) e (e+δ) (move p) := by
    simp only [polyChart,move,height,mul_add,add_assoc]
  unfold Carries at coarse
  have cm : Carries (centerHeight B e) e (e+δ) ω 0 F Q' := by
    filter_upwards [hm.continuousAt.tendsto.eventually (m0.symm ▸ coarse)] with p hc ht
    simpa only [chart,Q',Function.comp_apply] using hc ht
  have rm : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), 0<p.1 →
      AnalyticAt ℝ F (polyChart (centerHeight B e) e (e+δ) p) := by
    filter_upwards [hm.continuousAt.tendsto.eventually (m0.symm ▸ regF)] with p hc ht
    simpa only [chart] using hc ht
  have cen (s : ℕ) (t : ℝ) : polyChart (centerHeight B e) e s (t,0)=centerPoint e B t := by
    apply Complex.ext <;> simp only [polyChart,centerPoint,centerHeight,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,smul_eq_mul,mul_zero,mul_one,add_zero,zero_add]
  have matched (j : ℕ) (hj : j<r) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      t^ω*angularDerivative Q' j (t,0)=t^(l+δ*j)*angularDerivative W j (t,0) := by
    filter_upwards [normalized_vertical_measurement (j:=j) hQ' cm rm,
      normalized_vertical_measurement (j:=j) hW balanced regD,jets j hj] with t hq hw hjt
    rw [cen] at hq hw
    rw [←hq,hjt,Nat.add_mul,pow_add]
    calc
      t^(e*j)*t^(δ*j)*Characteristic.verticalDerivs j D (centerPoint e B t) =
        t^(δ*j)*(t^(e*j)*Characteristic.verticalDerivs j D (centerPoint e B t)) := by ring
      _ = _ := by rw [hw,pow_add]; ring
  obtain ⟨G,hG⟩ := inherited_taylor_cancellation hδ hη weight hQ' hW matched
  refine ⟨G,fun u => ⟨(hG u).1,?_⟩⟩
  let qmap := fun p : ℝ × ℝ => (p.1,p.1^(η-δ)*p.2)
  let wmap := fun p : ℝ × ℝ => (p.1,p.1^η*p.2)
  have hqm : AnalyticAt ℝ qmap (0,u) :=
    analyticAt_fst.prod ((analyticAt_fst.pow _).mul analyticAt_snd)
  have hwm : AnalyticAt ℝ wmap (0,u) :=
    analyticAt_fst.prod ((analyticAt_fst.pow _).mul analyticAt_snd)
  have q0 : qmap (0,u)=(0,0) := by simp [qmap,zero_pow (Nat.sub_pos_of_lt hη).ne']
  have w0 : wmap (0,u)=(0,0) := by simp [wmap,zero_pow (hδ.trans hη).ne']
  have qchart (p : ℝ × ℝ) : polyChart (centerHeight B e) e (e+η) p =
      polyChart (centerHeight B e) e (e+δ) (qmap p) := by
    simp only [polyChart,qmap,←mul_assoc,←pow_add]
    rw [show e+δ+(η-δ)=e+η by omega]
  have wchart (p : ℝ × ℝ) : polyChart (centerHeight B e) e (e+η) p =
      polyChart (centerHeight B e) e e (wmap p) := by
    simp only [polyChart,wmap,pow_add,mul_assoc]
  unfold Carries at cm balanced ⊢
  filter_upwards [hqm.continuousAt.tendsto.eventually (q0.symm ▸ cm),
    hwm.continuousAt.tendsto.eventually (w0.symm ▸ balanced),(hG u).2] with p hc hb hg ht
  change F (polyChart (centerHeight B e) e (e+η) p)-D (polyChart (centerHeight B e) e (e+η) p)=_
  rw [qchart,hc ht,←qchart,wchart,hb ht]
  exact hg ht

end MixedLoewner.RamifiedTrace
