import MixedLoewner.GermProjectedCharts

/-! Real complexifications have real face polynomials of the full packet degree. -/
noncomputable section
open Polynomial Complex Filter
open scoped ComplexConjugate Topology
namespace MixedLoewner.PuiseuxSheets

/-- A complex polynomial real on the real axis descends coefficientwise. -/
theorem descends_of_real_values (q : ℂ[X]) (hq : ∀ v : ℝ, (q.eval (v:ℂ)).im = 0) :
    ∃ g : ℝ[X], g.map ofRealHom = q := by
  have hc : q.map (starRingEnd ℂ) = q := by
    apply eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_
    rintro _ ⟨v,rfl⟩
    change (q.map (starRingEnd ℂ)).eval (v:ℂ) = q.eval (v:ℂ)
    calc
      _ = (q.map (starRingEnd ℂ)).eval ((starRingEnd ℂ) (v:ℂ)) := by simp
      _ = conj (q.eval (v:ℂ)) := by rw [eval_map,eval₂_at_apply]
      _ = _ := conj_eq_iff_im.mpr (hq v)
  have hcoeff (i : ℕ) : (((q.coeff i).re : ℝ) : ℂ) = q.coeff i := by
    apply conj_eq_iff_re.mp
    simpa only [coeff_map] using congrArg (fun P : ℂ[X] => P.coeff i) hc
  refine ⟨∑ j ∈ Finset.range (q.natDegree+1), C (q.coeff j).re * X^j,?_⟩
  conv_rhs => rw [q.as_sum_range_C_mul_X_pow]
  simp only [Polynomial.map_sum,Polynomial.map_mul,
    map_C,Polynomial.map_pow,map_X,ofRealHom_eq_coe,hcoeff]

/-- For an actual real holomorphic extension, division by the real chart
monomial preserves reality and continuity carries it to the boundary. -/
theorem PreparedGerm.real_face {F : ℂ × ℂ → ℂ} (P : PreparedGerm F)
    (hreal : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), (F (embedPair z)).im = 0)
    (b : ℕ → ℝ) {p : ℕ} (hp : 0 < p) (hb : b 0 = 0) :
    let bc := fun j => (b j:ℂ)
    let q := C (P.unit (0,0)) * P.system.contactFace bc p
    ∃ g : ℝ[X], g.map ofRealHom = q ∧ g.natDegree = (P.system.contactPacket bc p).card := by
  let bc := fun j => (b j:ℂ)
  let q := C (P.unit (0,0)) * P.system.contactFace bc p
  have hb0 : bc 0 = 0 := by simp [bc,hb]
  have h (v : ℝ) := ramified_unit_chart P.roots P.analytic P.factorization P.analyticUnit P.nonzeroUnit bc hp hb0 (v:ℂ)
  obtain ⟨g,hg⟩ := descends_of_real_values q (by
    intro v
    let a (t : ℝ) : ℂ × ℂ := ((t:ℂ),(v:ℂ))
    let y (t : ℝ) : ℝ × ℝ := (t^P.e, realCenter b p t+t^p*v)
    have ha : Tendsto a (𝓝[>] 0) (𝓝 (0,(v:ℂ))) := by
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      simpa [a] using (show Continuous a by fun_prop).continuousAt (x := 0)
    have hy0 : y 0 = (0,0) := by
      have hbc : realCenter b p 0 = 0 := by
        obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
        simp [realCenter,Finset.sum_range_succ',pow_succ,hb]
      simp [y,zero_pow P.positive.ne',zero_pow hp.ne',hbc]
    have hy : Tendsto y (𝓝[>] 0) (𝓝 (0,0)) := by
      rw [← hy0]
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      change ContinuousAt y 0
      unfold y realCenter
      fun_prop
    have hmap (t : ℝ) : chartMap P.e p bc (a t) = embedPair (y t) := by
      simp [chartMap,a,y,embedPair,bc,ofReal_realCenter]
    let H := P.system.unitChart P.unit bc p
    have hlim : Tendsto (fun t => (H (a t)).im) (𝓝[>] 0) (𝓝 (q.eval (v:ℂ)).im) := by
      have hbdy : H (0,(v:ℂ)) = q.eval (v:ℂ) := (h v).2.2.1
      rw [← hbdy]
      exact Complex.continuous_im.continuousAt.tendsto.comp ((h v).2.1.continuousAt.tendsto.comp ha)
    apply tendsto_nhds_unique_of_eventuallyEq hlim (tendsto_const_nhds (x := (0:ℝ)))
    filter_upwards [ha.eventually (h v).2.2.2,hy.eventually hreal,self_mem_nhdsWithin] with t ht hy' htpos
    have ht' : 0 < t := htpos
    rw [hmap] at ht
    have him := congrArg Complex.im ht
    change (F (embedPair (y t))).im = ((t:ℂ)^_ * H (a t)).im at him
    rw [hy',← ofReal_pow,im_ofReal_mul] at him
    exact (mul_eq_zero.mp him.symm).resolve_left (pow_ne_zero _ ht'.ne'))
  exact ⟨g,hg,(natDegree_map_eq_of_injective ofRealHom.injective g).symm.trans
    ((congrArg natDegree hg).trans (h 0).1)⟩


theorem regular_germ_real_face {F : ℂ × ℂ → ℂ} (hF : AnalyticAt ℂ F (0,0))
    (hr : ¬ ∀ᶠ z : ℂ in 𝓝 0, F (0,z)=0)
    (hreal : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), (F (embedPair z)).im = 0)
    (b : ℕ → ℝ) {p : ℕ} (hp : 0 < p) (hb : b 0 = 0) :
    let P := prepareGerm hF hr
    let bc := fun j => (b j:ℂ)
    let q := C (P.unit (0,0)) * P.system.contactFace bc p
    ∃ g : ℝ[X], g.map ofRealHom = q ∧ g.natDegree = (P.system.contactPacket bc p).card := by
  exact (prepareGerm hF hr).real_face hreal b hp hb

private theorem real_polynomial_iterated (g : ℝ[X]) (j : ℕ) :
    iteratedDeriv j (fun v : ℝ => g.eval v) = fun v => (derivative^[j] g).eval v := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply']
    exact funext fun v => (derivative^[j] g).deriv

/-- A single genuine real polynomial supplies every projected face row for
the chart, with degree exactly the number of Puiseux sheets in its packet. -/
theorem PreparedGerm.real_rows {F : ℂ × ℂ → ℂ} (P : PreparedGerm F) (hF : AnalyticAt ℂ F (0,0))
    (hreal : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), (F (embedPair z)).im = 0)
    (b : ℕ → ℝ) {p : ℕ} (hp : P.e < p)
    (hb : ∀ j ≤ P.e, b j = 0) :
    let S := P.system
    let bc := fun j => (b j:ℂ)
    ∃ g : ℝ[X], g.map ofRealHom = C (P.unit (0,0))*S.contactFace bc p ∧
      g.natDegree = (S.contactPacket bc p).card ∧
      ∀ (cs : List ℝ), cs.length ≤ g.natDegree → ∀ v : ℝ,
      ∃ H : ℝ × ℝ → ℝ, AnalyticAt ℝ H (0,v) ∧
        Characteristic.Carries (realCenter b p) P.e p (S.chartWeight bc p-cs.length*p) v
          (Characteristic.directions (cs.map Characteristic.transDirection) (realInput F)) H ∧
        H (0,v) = (derivative^[cs.length] g).eval v := by
  let bc := fun j => (b j:ℂ)
  let q := C (P.unit (0,0)) * P.system.contactFace bc p
  obtain ⟨g,hg,hd⟩ := P.real_face hreal b (P.positive.trans hp) (hb 0 (Nat.zero_le _))
  refine ⟨g,hg,hd,?_⟩
  intro cs hc v
  obtain ⟨H,hA,hcarry,hinit⟩ := ramified_projected_profile P.positive hF P.roots P.analytic P.factorization
    P.analyticUnit P.nonzeroUnit b hp hb cs (hd ▸ hc) v
  refine ⟨H,hA,hcarry,hinit.trans ?_⟩
  have hev (a : ℝ) : (q.eval (a:ℂ)).re = g.eval a := by
    change (eval (ofRealHom a) (C (P.unit (0,0)) * P.system.contactFace bc p)).re = _
    rw [← hg,eval_map,eval₂_at_apply]
    rfl
  have hf : (fun a : ℝ => (P.unit (0,0)*(P.system.contactFace bc p).eval (a:ℂ)).re) =
      fun a => g.eval a := funext fun a => by simpa [q] using hev a
  change iteratedDeriv cs.length (fun a : ℝ => (P.unit (0,0)*(P.system.contactFace bc p).eval (a:ℂ)).re) v = _
  rw [hf,real_polynomial_iterated]


theorem regular_germ_real_derivative_rows {F : ℂ × ℂ → ℂ} (hF : AnalyticAt ℂ F (0,0))
    (hr : ¬ ∀ᶠ z : ℂ in 𝓝 0, F (0,z)=0)
    (hreal : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), (F (embedPair z)).im = 0)
    (b : ℕ → ℝ) {p : ℕ} (hp : (prepareGerm hF hr).e < p)
    (hb : ∀ j ≤ (prepareGerm hF hr).e, b j = 0) :
    let P := prepareGerm hF hr
    let S := P.system
    let bc := fun j => (b j:ℂ)
    ∃ g : ℝ[X], g.natDegree = (S.contactPacket bc p).card ∧
      ∀ (cs : List ℝ), cs.length ≤ g.natDegree → ∀ v : ℝ,
      ∃ H : ℝ × ℝ → ℝ, AnalyticAt ℝ H (0,v) ∧
        Characteristic.Carries (realCenter b p) P.e p (S.chartWeight bc p-cs.length*p) v
          (Characteristic.directions (cs.map Characteristic.transDirection) (realInput F)) H ∧
        H (0,v) = (derivative^[cs.length] g).eval v := by
  obtain ⟨g,_,hd,hh⟩ := (prepareGerm hF hr).real_rows hF hreal b hp hb
  exact ⟨g,hd,hh⟩

end MixedLoewner.PuiseuxSheets
