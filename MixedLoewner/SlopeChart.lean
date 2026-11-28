import MixedLoewner.AngularChartIdentity
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # The angular chart in the true Cartesian slope t=y/x

For a unit tangent direction u, the parametrization is
h(t)=u exp(i arctan t). On the real line its Cartesian coordinates in the
frame u are (1,t)/sqrt(1+t²). For |t|<1, it sends the upper half-plane
exactly to the inward side of the angular unit circle.
-/
noncomputable section
open Complex Set Filter Metric MixedLoewner.Crossings
open scoped BigOperators Topology
namespace MixedLoewner.Analytic

def slopeDirection (u t : ℂ) : ℂ := u * anglePoint (Complex.arctan t)

private theorem arctan_zero : Complex.arctan 0 = 0 := by simp [Complex.arctan]

private theorem analytic_arctan_zero : AnalyticAt ℂ Complex.arctan 0 := by
  have hrat : AnalyticAt ℂ (fun z : ℂ => (1+z*I)/(1-z*I)) 0 :=
    (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).div
      (analyticAt_const.sub (analyticAt_id.mul analyticAt_const)) (by norm_num)
  exact analyticAt_const.mul (hrat.clog (by simp))

private theorem arctan_deriv_zero : HasDerivAt Complex.arctan 1 0 := by
  let g := fun z : ℂ => (1+z*I)/(1-z*I)
  have hn := (hasDerivAt_id (0:ℂ)).mul_const I
  have hg : HasDerivAt g (2*I) 0 := by
    convert (hn.const_add 1).div (hn.const_sub 1) (by norm_num) using 1; norm_num [g]; ring
  have h0 : g 0 = 1 := by simp [g]
  have hlog := (Complex.hasDerivAt_log (show g 0 ∈ slitPlane by rw [h0]; exact one_mem_slitPlane)).comp 0 hg
  convert hlog.const_mul (-I/2) using 1
  simp only [h0,inv_one,one_mul]
  ring_nf
  norm_num

theorem slopeDirection_zero (u : ℂ) : slopeDirection u 0 = u := by
  simp [slopeDirection,arctan_zero,anglePoint]

theorem slopeDirection_analytic (u : ℂ) : AnalyticAt ℂ (slopeDirection u) 0 :=
  analyticAt_const.mul ((anglePoint_analytic _).comp analytic_arctan_zero)

theorem slopeDirection_deriv_ne {u : ℂ} (hu : ‖u‖ = 1) : deriv (slopeDirection u) 0 ≠ 0 := by
  have hun : u ≠ 0 := by intro hh; simp [hh] at hu
  have h := (((anglePoint_analytic _).differentiableAt.hasDerivAt.comp 0 arctan_deriv_zero).const_mul u)
  change deriv (fun z => u * (anglePoint ∘ Complex.arctan) z) 0 ≠ 0
  rw [h.deriv]
  exact mul_ne_zero hun (mul_ne_zero (anglePoint_deriv_ne _) one_ne_zero)

theorem slopeDirection_on_real {u : ℂ} (hu : ‖u‖ = 1) (t : ℝ) : ‖slopeDirection u t‖ = 1 := by
  simp [slopeDirection,←Complex.ofReal_arctan,norm_mul,norm_anglePoint,hu]

theorem slopeDirection_cartesian (u : ℂ) (t : ℝ) :
    slopeDirection u t = u * (((1/Real.sqrt (1+t^2) : ℝ):ℂ) * (1 + (t:ℂ)*I)) := by
  unfold slopeDirection anglePoint
  rw [←Complex.ofReal_arctan,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,
    Real.cos_arctan,Real.sin_arctan]
  push_cast
  ring

/-- The complex slope chart preserves the upper side, including at arbitrarily
high contact of an actual output root with the real diameter. -/
theorem slopeDirection_upper {u t : ℂ} (hu : ‖u‖ = 1) (ht : ‖t‖ < 1) :
    ‖slopeDirection u t‖ < 1 ↔ 0 < t.im := by
  have htI : ‖t*I‖ < 1 := by simpa [norm_mul] using ht
  have hn : 1+t*I ≠ 0 := by
    intro h
    have hh : t*I = -1 := by linear_combination h
    simp [hh] at htI
  have hd : 1-t*I ≠ 0 := by
    intro h
    have hh := (sub_eq_zero.mp h).symm
    simp [hh] at htI
  have hq := norm_pos_iff.mpr (div_ne_zero hn hd)
  have hdiff : ‖1+t*I‖^2 - ‖1-t*I‖^2 = -4*t.im := by
    simp [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    ring
  have hlt : ‖(1+t*I)/(1-t*I)‖ < 1 ↔ 0 < t.im := by
    rw [norm_div,div_lt_one (norm_pos_iff.mpr hd)]
    rw [←sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
    constructor <;> intro h <;> linarith
  rw [slopeDirection,norm_mul,hu,one_mul,upper_iff_inward]
  have him : (Complex.arctan t).im = -(Real.log ‖(1+t*I)/(1-t*I)‖)/2 := by
    simp [Complex.arctan,Complex.mul_im,Complex.log_re,Complex.div_im,Complex.div_re]
    ring
  rw [him,←hlt,←Real.log_neg_iff hq]
  constructor <;> intro h <;> linarith

/-- The actual signed ray formula in the exact slope parameter, on the physical
circle whose longitudinal coordinate is ρ/sqrt(1+t²). -/
theorem slope_chart_charge {f : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) {e : ℕ} (lower : ∀ j < e, ∀ z : ℂ, p j (fun _ => z) = 0)
    (first : ∃ z : ℂ, p e (fun _ => z) ≠ 0) (hi : IsolatedZero f)
    {u : ℂ} (hu : ‖u‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    let m := (initialAngular p e).roots.count u
    ∃ (c : ℂ) (r : ℝ), c ≠ 0 ∧ 0 < r ∧ r < ε ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      let g := fun t : ℝ => f ((ρ:ℂ)*u*((1/Real.sqrt (1+t^2) : ℝ):ℂ)*(1+(t:ℂ)*I))/(ρ:ℂ)^e/c
      ∃ S : Finset ℝ, (∀ t : ℝ, t ∈ S ↔ t ∈ Ioo (-r) r ∧ (g t).re = 0) ∧
        ∑ t ∈ S, crossingCharge g t = (m:ℤ) -
          2*(upperSemidiskCount (chartOutput p e (slopeDirection u) c ρ) r : ℤ) := by
  simpa only [slopeDirection_zero,slopeDirection_cartesian,mul_assoc] using
    angular_chart_charge hp lower first hi (slopeDirection u) (slopeDirection_analytic u)
      (slopeDirection_deriv_ne hu) (slopeDirection_on_real hu) hε

end MixedLoewner.Analytic
