import MixedLoewner.PuiseuxFace
import MixedLoewner.WeightedChart

/-! # The actual prepared input and its characteristic projections on a chart

A holomorphic unit is carried through the ramification rather than discarded.
Its value at the base point multiplies the special-fiber face. Restriction
to real centers then supplies the input equality for the verified real
characteristic derivative chain.
-/
noncomputable section
open Polynomial Complex Filter
open scoped Topology
namespace MixedLoewner.PuiseuxSheets

variable {f : ℂ → ℂ[X]} {n : ℕ}

def System.chartWeight (S : System f n) (b : ℕ → ℂ) (p : ℕ) : ℕ :=
  ∑ i : Fin S.sheets.length, contact (S.coefficients i) b p

theorem System.packet_weight_le (S : System f n) (b : ℕ → ℂ) (p d : ℕ)
    (hd : d ≤ (S.contactPacket b p).card) : d*p ≤ S.chartWeight b p := by
  calc
    d*p ≤ (S.contactPacket b p).card*p := Nat.mul_le_mul_right p hd
    _ = ∑ i ∈ S.contactPacket b p, contact (S.coefficients i) b p := by
      have h : ∀ i ∈ S.contactPacket b p, contact (S.coefficients i) b p = p :=
        fun _ hi => (Finset.mem_filter.mp hi).2
      rw [Finset.sum_congr rfl h]
      simp
    _ ≤ S.chartWeight b p := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (by intros; omega)

def chartMap (e p : ℕ) (b : ℕ → ℂ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (z.1^e, centerSum b p z.1 + z.1^p*z.2)

private theorem chartMap_analytic (e p : ℕ) (b : ℕ → ℂ) (z : ℂ × ℂ) :
    AnalyticAt ℂ (chartMap e p b) z := by
  apply (analyticAt_fst.pow e).prod
  exact ((Finset.range p).analyticAt_sum fun j _ => (analyticAt_fst.pow j).mul analyticAt_const).add
    ((analyticAt_fst.pow p).mul analyticAt_snd)

private theorem centerSum_zero {b : ℕ → ℂ} {p : ℕ} (hp : 0 < p) : centerSum b p 0 = b 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  simp [centerSum,Finset.sum_range_succ',pow_succ]

theorem chartMap_zero {b : ℕ → ℂ} {e p : ℕ} (he : 0 < e) (hp : 0 < p) (hb : b 0 = 0) (v : ℂ) :
    chartMap e p b (0,v) = (0,0) := by simp [chartMap,zero_pow he.ne',zero_pow hp.ne',centerSum_zero hp,hb]

def System.unitChart (S : System f n) (u : ℂ × ℂ → ℂ) (b : ℕ → ℂ) (p : ℕ) (z : ℂ × ℂ) :=
  u (chartMap S.ramification p b z) * S.chart b p z

/-- Exact analytic chart at each v for a genuinely bivariate holomorphic germ
with prepared factorization F(x,y)=u(x,y) f(x)(y). -/
theorem System.prepared_chart (S : System f n) {F u : ℂ × ℂ → ℂ}
    (hfac : F =ᶠ[𝓝 (0,0)] (fun z => u z * (f z.1).eval z.2))
    (hu : AnalyticAt ℂ u (0,0)) {b : ℕ → ℂ} {p : ℕ} (hp : 0 < p) (hb : b 0 = 0) (v : ℂ) :
    AnalyticAt ℂ (S.unitChart u b p) (0,v) ∧
    S.unitChart u b p (0,v) = u (0,0) * (S.contactFace b p).eval v ∧
    ∀ᶠ z in 𝓝 ((0,v) : ℂ × ℂ),
      F (chartMap S.ramification p b z) = z.1^(S.chartWeight b p) * S.unitChart u b p z := by
  have hc := chartMap_analytic S.ramification p b ((0,v) : ℂ × ℂ)
  have he := chartMap_zero S.positive hp hb v
  refine ⟨(hu.comp_of_eq hc he).mul (S.chart_analytic b p v),?_,?_⟩
  · simp only [System.unitChart,he,System.chart_specialization]
  · have ht : Tendsto (chartMap S.ramification p b) (𝓝 (0,v)) (𝓝 (0,0)) := he ▸ hc.continuousAt.tendsto
    have hx : Tendsto Prod.fst (𝓝 ((0,v) : ℂ × ℂ)) (𝓝 (0:ℂ)) := continuous_fst.continuousAt.tendsto
    filter_upwards [ht.eventually hfac,hx.eventually (S.chart_identity b p)] with z hz hZ
    rw [hz]
    change u _ * (f (z.1^S.ramification)).eval (centerSum b p z.1+z.1^p*z.2) = _
    rw [hZ z.2]
    simp only [System.chartWeight,System.unitChart]
    ring

def realCenter (b : ℕ → ℝ) (p : ℕ) (t : ℝ) : ℝ := ∑ j ∈ Finset.range p, t^j * b j

theorem ofReal_realCenter (b : ℕ → ℝ) (p : ℕ) (t : ℝ) :
    ((realCenter b p t : ℝ) : ℂ) = centerSum (fun j => (b j : ℂ)) p t := by
  simp [realCenter,centerSum,Complex.ofReal_sum]

def embedPair (z : ℝ × ℝ) : ℂ × ℂ := ((z.1 : ℂ), (z.2 : ℂ))

private theorem embedPair_analytic (x : ℝ × ℝ) : AnalyticAt ℝ embedPair x :=
  ((ofRealCLM.analyticAt _).comp analyticAt_fst).prod ((ofRealCLM.analyticAt _).comp analyticAt_snd)

def realInput (F : ℂ × ℂ → ℂ) (w : ℂ) : ℝ := (F ((w.re : ℂ),(w.im : ℂ))).re

def System.realProfile (S : System f n) (u : ℂ × ℂ → ℂ) (b : ℕ → ℝ) (p : ℕ) (z : ℝ × ℝ) : ℝ :=
  (S.unitChart u (fun j => (b j : ℂ)) p (embedPair z)).re

theorem map_real_center (e p : ℕ) (b : ℕ → ℝ) (z : ℝ × ℝ) :
    let w := Characteristic.polyChart (realCenter b p) e p z
    ((w.re:ℂ),(w.im:ℂ)) = chartMap e p (fun j => (b j:ℂ)) (embedPair z) := by
  simp only [Characteristic.polyChart,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
    Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,smul_eq_mul,mul_one,mul_zero,
    add_zero,zero_add,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_add,ofReal_realCenter,chartMap,embedPair]

/-- Real restriction of the prepared input supplies the genuine chart equality
consumed by the mixed characteristic calculus. -/
theorem System.prepared_real_chart (S : System f n) {F u : ℂ × ℂ → ℂ}
    (hfac : F =ᶠ[𝓝 (0,0)] (fun z => u z * (f z.1).eval z.2))
    (hu : AnalyticAt ℂ u (0,0)) {b : ℕ → ℝ} {p : ℕ} (hp : 0 < p) (hb : b 0 = 0) (v : ℝ) :
    let G := S.realProfile u b p
    AnalyticAt ℝ G (0,v) ∧
    G (0,v) = (u (0,0) * (S.contactFace (fun j => (b j:ℂ)) p).eval (v:ℂ)).re ∧
    Characteristic.Carries (realCenter b p) S.ramification p
      (S.chartWeight (fun j => (b j:ℂ)) p) v (realInput F) G := by
  let bc (j : ℕ) : ℂ := b j
  have hb' : bc 0=0 := by simp [bc,hb]
  obtain ⟨hG,hval,he⟩ := S.prepared_chart hfac hu hp hb' (v:ℂ)
  have h0 : embedPair (0,v) = (0,(v:ℂ)) := by simp [embedPair]
  have hind := embedPair_analytic (0,v)
  have hreal := (reCLM.analyticAt _).comp ((hG.restrictScalars (𝕜 := ℝ)).comp_of_eq hind h0)
  refine ⟨hreal,?_,?_⟩
  · simpa only [System.realProfile,h0] using congrArg Complex.re hval
  · have hcont : Tendsto embedPair (𝓝 (0,v)) (𝓝 (0,(v:ℂ))) := h0 ▸ hind.continuousAt.tendsto
    filter_upwards [hcont.eventually he] with z hz
    intro _
    simpa only [realInput,map_real_center,System.realProfile,embedPair, ← Complex.ofReal_pow,
      Complex.re_ofReal_mul] using congrArg Complex.re hz

/-- The physical slope dB/dx on x=t^e, for a real center with order greater than e. -/
def centerSlope (b : ℕ → ℝ) (p e : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range p, t^(j-e) * ((j:ℝ)*b j/(e:ℝ))

theorem centerSlope_analytic (b : ℕ → ℝ) (p e : ℕ) :
    AnalyticAt ℝ (centerSlope b p e) 0 :=
  (Finset.range p).analyticAt_sum fun i _ => (analyticAt_id.pow (i-e)).mul analyticAt_const

theorem centerSlope_zero {b : ℕ → ℝ} (p e : ℕ) (hb : ∀ j ≤ e, b j = 0) :
    centerSlope b p e 0 = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : j ≤ e
  · simp [hb j h]
  · simp [zero_pow (by omega : j-e ≠ 0)]

theorem realCenter_deriv {b : ℕ → ℝ} (p e : ℕ) (he : 0 < e) (hb : ∀ j ≤ e, b j = 0) (t : ℝ) :
    HasDerivAt (realCenter b p) ((e:ℝ)*t^(e-1)*centerSlope b p e t) t := by
  have ha := HasDerivAt.sum (u := Finset.range p) (fun j _ => (hasDerivAt_pow j t).mul_const (b j))
  convert ha using 1
  unfold centerSlope
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ≤ e
  · simp [hb j hj]
  · have hpow : t^(e-1)*t^(j-e) = t^(j-1) := by rw [←pow_add]; congr 1; omega
    have hen : (e:ℝ) ≠ 0 := by exact_mod_cast he.ne'
    field_simp
    linear_combination (e:ℝ)*(j:ℝ)*b j*hpow

/-- If F is the holomorphic extension of the input, every product of d real
characteristic directions has a normalized analytic profile of weight K-dp.
At t=0 this is the dth derivative of the actual face with its unit restored. -/
theorem System.prepared_projected_profile (S : System f n) {F u : ℂ × ℂ → ℂ}
    (hF : AnalyticAt ℂ F (0,0))
    (hfac : F =ᶠ[𝓝 (0,0)] (fun z => u z * (f z.1).eval z.2))
    (hu : AnalyticAt ℂ u (0,0)) (b : ℕ → ℝ) (p : ℕ) (hp : S.ramification < p)
    (hb : ∀ j ≤ S.ramification, b j = 0) (cs : List ℝ)
    (hc : cs.length ≤ (S.contactPacket (fun j => (b j:ℂ)) p).card) (v : ℝ) :
    let bc := fun j => (b j:ℂ)
    let k := S.chartWeight bc p - cs.length*p
    ∃ H : ℝ × ℝ → ℝ, AnalyticAt ℝ H (0,v) ∧
      Characteristic.Carries (realCenter b p) S.ramification p k v
        (Characteristic.directions (cs.map Characteristic.transDirection) (realInput F)) H ∧
      H (0,v) = iteratedDeriv cs.length
        (fun a : ℝ => (u (0,0) * (S.contactFace bc p).eval (a:ℂ)).re) v := by
  let bc := fun j => (b j:ℂ)
  let K := S.chartWeight bc p
  let k := K - cs.length*p
  have hweight : k+cs.length*p = K := Nat.sub_add_cancel (S.packet_weight_le bc p cs.length hc)
  let G := S.realProfile u b p
  let D := centerSlope b p S.ramification
  have hsb := centerSlope_analytic b p S.ramification
  have hs0 := centerSlope_zero p S.ramification hb
  have hp0 := S.positive.trans hp
  have hb0 := hb 0 (Nat.zero_le _)
  have hfaces (w : ℝ) := S.prepared_real_chart hfac hu hp0 hb0 w
  obtain ⟨hG,_,hcarry⟩ := hfaces v
  let H := Characteristic.derivedProfile S.ramification p D cs k G
  refine ⟨H, Characteristic.derivedProfile_analytic hG hsb _ _ _ _, ?_, ?_⟩
  · refine Characteristic.directions_normalized S.positive hp hsb
      (Eventually.of_forall (realCenter_deriv p _ S.positive hb)) hG ?_ cs k ?_
    · have hemb : AnalyticAt ℝ (fun z : ℂ => ((z.re:ℂ),(z.im:ℂ))) 0 :=
        ((ofRealCLM.analyticAt _).comp (reCLM.analyticAt _)).prod
          ((ofRealCLM.analyticAt _).comp (imCLM.analyticAt _))
      have hU : AnalyticAt ℝ (realInput F) 0 := (reCLM.analyticAt _).comp
        ((hF.restrictScalars (𝕜 := ℝ)).comp_of_eq hemb (by simp))
      have hmap : ContinuousAt (Characteristic.polyChart (realCenter b p) S.ramification p) (0,v) := by
        unfold Characteristic.polyChart realCenter
        fun_prop
      have hbase : Characteristic.polyChart (realCenter b p) S.ramification p (0,v) = 0 := by
        have he : realCenter b p 0 = b 0 := by
          apply Complex.ofReal_injective
          rw [ofReal_realCenter]; simp only [Complex.ofReal_zero,centerSum_zero hp0]
        simp [Characteristic.polyChart,zero_pow S.positive.ne',zero_pow hp0.ne',he,hb0]
      have ht : Tendsto (Characteristic.polyChart (realCenter b p) S.ramification p)
          (𝓝 (0,v)) (𝓝 0) := hbase ▸ hmap.tendsto
      exact (ht.eventually hU.eventually_analyticAt).mono fun _ hz _ => hz
    · rw [hweight]
      exact hcarry
  · have hbnd := Characteristic.derivedProfile_boundary hp hsb hs0 cs k hG
    have hface : (fun w => G (0,w)) =
        fun a : ℝ => (u (0,0) * (S.contactFace bc p).eval (a:ℂ)).re :=
      funext (fun w => (hfaces w).2.1)
    change H (0,v) = _
    exact hbnd.trans (congrArg (fun g : ℝ → ℝ => iteratedDeriv cs.length g v) hface)

end MixedLoewner.PuiseuxSheets
