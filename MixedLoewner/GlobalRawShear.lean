import MixedLoewner.RawShear
import MixedLoewner.ContinueProfile
import Mathlib.Analysis.Calculus.MeanValue

/-! # The fitted first shear on every real slope -/
noncomputable section
open Filter Set Metric Polynomial
open scoped Topology BigOperators
namespace MixedLoewner.Characteristic

def zeroPrimitive (P : ℝ[X]) : ℝ[X] :=
  P.sum fun n a => monomial (n+1) (a/((n:ℝ)+1))

theorem derivative_zeroPrimitive (P : ℝ[X]) : (zeroPrimitive P).derivative=P := by
  unfold zeroPrimitive Polynomial.sum
  rw [map_sum]
  calc
    _ = ∑ j ∈ P.support, monomial j (P.coeff j) := Finset.sum_congr rfl (fun j _ => by
      rw [derivative_monomial_succ,div_mul_cancel₀ _ (by positivity)])
    _ = _ := sum_monomial_eq P

theorem zeroPrimitive_zero (P : ℝ[X]) : (zeroPrimitive P).eval 0=0 := by
  simp [zeroPrimitive,Polynomial.sum,eval_finset_sum,eval_monomial]

theorem zeroPrimitive_local {P : ℝ[X]} {J : ℝ → ℝ} (hJ : AnalyticAt ℝ J 0) (h0 : J 0=0)
    (hder : deriv J =ᶠ[𝓝 0] P.eval) : J =ᶠ[𝓝 0] (zeroPrimitive P).eval := by
  have h := hJ.eventually_analyticAt.and hder
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp h
  have eqd := isOpen_ball.eqOn_of_deriv_eq (convex_ball (0:ℝ) r).isPreconnected
    (fun _ hv => (hball hv).1.differentiableAt.differentiableWithinAt)
    (fun v _ => ((zeroPrimitive P).hasDerivAt v).differentiableAt.differentiableWithinAt)
    (fun v hv => (hball hv).2.trans (by rw [((zeroPrimitive P).hasDerivAt v).deriv,derivative_zeroPrimitive]))
    (Metric.mem_ball_self hr) (h0.trans (zeroPrimitive_zero P).symm)
  exact Filter.mem_of_superset (Metric.ball_mem_nhds _ hr) (fun _ hv => eqd hv)

/-- The boundary of the first shear becomes a positive primitive after adding
the displayed multiple of the projection. This correction vanishes at every
projection zero. -/
def rawCorrected {d : ℕ} (c w : Fin d → ℝ) (B b' : ℝ → ℝ) (e s h : ℕ) (F : ℂ → ℝ)
    (P : ℝ×ℝ → ℝ) (z : ℝ×ℝ) :=
  characteristicY c w F (polyChart B e s z) +
    b' z.1 * characteristicH c F (polyChart B e s z) * (∑ i,w i/(1+c i*b' z.1)) +
    z.1^(h+(s-e)) * ((s:ℝ)/e*z.2*P z)

theorem raw_first_shear_extension {d e s h : ℕ} (hd : 0<d) (he : 0<e) (hes : e<s)
    (c w : Fin d → ℝ) (hw : ∑ i,w i=1) {B b' : ℝ → ℝ} (hb : AnalyticAt ℝ b' 0) (h0 : b' 0=0)
    (hB : ∀ᶠ t in 𝓝 0, HasDerivAt B ((e:ℝ)*t^(e-1)*b' t) t)
    {F : ℂ → ℝ} {A P : ℝ×ℝ → ℝ} (hA : AnalyticAt ℝ A (0,0)) (hP : AnalyticAt ℝ P (0,0))
    (hF : ∀ᶠ z : ℝ×ℝ in 𝓝 (0,0), 0<z.1 → AnalyticAt ℝ F (polyChart B e s z))
    (hraw : Carries B e s 0 0 F A) (hproj : Carries B e s h 0 (characteristicH c F) P)
    (q : ℝ[X]) (hq : q ≠ 0) (hp0 : (fun a : ℝ => P (0,a)) =ᶠ[𝓝 0] q.eval)
    (traces : ∀ j < d, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j F (polyChart B e s (t,0))=0)
    (W : ℝ × ℝ → ℝ) (hline : ∀ v : ℝ, AnalyticAt ℝ W (0,v))
    (hrep : ∀ v : ℝ, ∀ᶠ z : ℝ × ℝ in 𝓝 (0,v), 0<z.1 → W z = rawCorrected c w B b' e s h F P z) :
    ∃ Z : ℝ×ℝ → ℝ, ∀ v : ℝ, AnalyticAt ℝ Z (0,v) ∧
      Z (0,v) = ((h+s:ℕ):ℝ)/e*(zeroPrimitive q).eval v ∧
      ∀ᶠ z : ℝ×ℝ in 𝓝 (0,v), W z=z.1^(h+(s-e))*Z z := by
  have nq : ¬ ∀ᶠ a in 𝓝 (0:ℝ), P (0,a)=0 := by
    intro hh
    have eq0 : q.eval =ᶠ[𝓝 (0:ℝ)] (fun _ => (0:ℝ)) := hp0.symm.trans hh
    have hz := (AnalyticOnNhd.eval_polynomial (𝕜:=ℝ) q).eq_of_eventuallyEq analyticOnNhd_const eq0
    exact hq (Polynomial.funext (fun a => by simpa using congrFun hz a))
  obtain ⟨S,J,hS,hJ,hJ0,hdJ,fit,face⟩ := raw_first_shear hd he hes c w hw hb h0 hB hA hP hF hraw hproj nq traces
  have hj := zeroPrimitive_local hJ hJ0 (hdJ.trans hp0)
  let C0 : ℝ := ((h+s:ℕ):ℝ)/e
  let Q := Polynomial.C C0*zeroPrimitive q
  let S' (z : ℝ×ℝ) := S z+(s:ℝ)/e*z.2*P z
  have hS' : AnalyticAt ℝ S' (0,0) := hS.add ((analyticAt_const.mul analyticAt_snd).mul hP)
  have he' : ∀ᶠ z : ℝ×ℝ in 𝓝 (0,0), 0<z.1 → W z=z.1^(h+(s-e))*S' z := by
    filter_upwards [fit,hrep 0] with z hz hw ht
    rw [hw ht]
    simp only [rawCorrected,hz ht,S']; ring
  have hs' : (fun v : ℝ => S' (0,v)) =ᶠ[𝓝 0] Q.eval := by
    filter_upwards [face,hj] with v hv hjv
    simp only [S',Q,eval_mul,eval_C,C0,hv,hjv]
    ring
  obtain ⟨G,hg⟩ := continue_polynomial_profile _ Q hline hS' he' hs'
  exact ⟨G,fun v => ⟨(hg v).1,by simpa [Q,C0] using (hg v).2.1,(hg v).2.2⟩⟩

theorem raw_first_shear_global {d e s h : ℕ} (hd : 0<d) (he : 0<e) (hes : e<s)
    (c w : Fin d → ℝ) (hw : ∑ i,w i=1) {B b' : ℝ → ℝ} (hb : AnalyticAt ℝ b' 0) (h0 : b' 0=0)
    (hB : ∀ᶠ t in 𝓝 0, HasDerivAt B ((e:ℝ)*t^(e-1)*b' t) t)
    {F : ℂ → ℝ} {A P : ℝ×ℝ → ℝ} (hA : AnalyticAt ℝ A (0,0)) (hP : AnalyticAt ℝ P (0,0))
    (hF : ∀ᶠ z : ℝ×ℝ in 𝓝 (0,0), 0<z.1 → AnalyticAt ℝ F (polyChart B e s z))
    (hraw : Carries B e s 0 0 F A) (hproj : Carries B e s h 0 (characteristicH c F) P)
    (q : ℝ[X]) (hq : q ≠ 0) (hp0 : (fun a : ℝ => P (0,a)) =ᶠ[𝓝 0] q.eval)
    (traces : ∀ j < d, ∀ᶠ t in 𝓝[>] (0:ℝ), verticalDerivs j F (polyChart B e s (t,0))=0)
    (hline : ∀ v : ℝ, AnalyticAt ℝ (rawCorrected c w B b' e s h F P) (0,v)) :
    ∃ Z : ℝ×ℝ → ℝ, ∀ v : ℝ, AnalyticAt ℝ Z (0,v) ∧
      Z (0,v) = ((h+s:ℕ):ℝ)/e*(zeroPrimitive q).eval v ∧
      ∀ᶠ z : ℝ×ℝ in 𝓝 (0,v), rawCorrected c w B b' e s h F P z=z.1^(h+(s-e))*Z z := by
  exact raw_first_shear_extension hd he hes c w hw hb h0 hB hA hP hF hraw hproj q hq hp0 traces
    _ hline (fun _ => Eventually.of_forall fun _ _ => rfl)

end MixedLoewner.Characteristic
