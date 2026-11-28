import MixedLoewner.AnalyticTraceExistence
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Pow

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
/-! # Differential traces on a convergent ramified moving center -/
open Filter Set MixedLoewner.Interpolation
open scoped Topology BigOperators
namespace MixedLoewner.RamifiedTrace
noncomputable section

/-- Characteristic abscissa for `x=t^e` and `b(x)=t^(e+1)B(t)`. -/
def characteristicAbscissa (e : ℕ) (c : ℝ) (B : ℝ → ℝ) (t : ℝ) : ℝ :=
  t^e + c*t^(e+1)*B t

/-- The rate of change of the characteristic abscissa relative to `x=t^e`. -/
def centerSpeed (e : ℕ) (c : ℝ) (B : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 + c/e*t*((e+1 : ℝ)*B t + t*deriv B t)

def centerMultiplier (e : ℕ) (c : ℝ) (B : ℝ → ℝ) (t : ℝ) : ℝ :=
  (centerSpeed e c B t)⁻¹

theorem centerSpeed_analytic {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0) (e : ℕ) (c : ℝ) :
    AnalyticAt ℝ (centerSpeed e c B) 0 :=
  analyticAt_const.add ((analyticAt_const.mul analyticAt_id).mul
    ((analyticAt_const.mul hB).add (analyticAt_id.mul hB.deriv)))

theorem centerMultiplier_analytic {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0) (e : ℕ) (c : ℝ) :
    AnalyticAt ℝ (centerMultiplier e c B) 0 ∧ centerMultiplier e c B 0 = 1 :=
  ⟨(centerSpeed_analytic hB e c).inv (by simp [centerSpeed]), by simp [centerMultiplier, centerSpeed]⟩

theorem characteristicAbscissa_derivative {B : ℝ → ℝ} {t : ℝ}
    (hB : DifferentiableAt ℝ B t) (e : ℕ) (he : 0 < e) (c : ℝ) :
    HasDerivAt (characteristicAbscissa e c B) ((e : ℝ)*t^(e-1)*centerSpeed e c B t) t := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have hp : HasDerivAt (characteristicAbscissa (j+1) c B)
      (((j+1 : ℕ) : ℝ)*t^(j+1-1) + (c*(((j+1+1 : ℕ) : ℝ)*t^(j+1+1-1))*B t +
        c*t^(j+1+1)*deriv B t)) t :=
    HasDerivAt.add (hasDerivAt_pow (j+1) t)
      (HasDerivAt.mul ((hasDerivAt_pow (j+1+1) t).const_mul c) hB.hasDerivAt)
  convert hp using 1
  simp only [Nat.succ_eq_add_one, centerSpeed, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp [show (j : ℝ)+1 ≠ 0 by positivity]
  ring

/-- Iterated ordinary derivatives expressed in the characteristic abscissa. -/
def abscissaDerivative (q f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | s+1 => fun t => deriv (abscissaDerivative q f s) t / deriv q t

private theorem power_step {B U : ℝ → ℝ} {t : ℝ} (hB : DifferentiableAt ℝ B t)
    (hU : DifferentiableAt ℝ U t) (ht : 0 < t) (e : ℕ) (he : 0 < e) (k : ℕ) (c : ℝ) :
    deriv (fun z => z^(k+e)*U z) t / deriv (characteristicAbscissa e c B) t =
      t^k*(centerMultiplier e c B t *
        ((((k+e : ℕ) : ℝ)/e)*U t+(e : ℝ)⁻¹*(t*deriv U t))) := by
  rw [((hasDerivAt_pow (k+e) t).mul hU.hasDerivAt).deriv,
    (characteristicAbscissa_derivative hB e he c).deriv]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  by_cases Hspeed : centerSpeed (j+1) c B t = 0
  · simp [centerMultiplier, Nat.succ_eq_add_one, Hspeed]
  · simp only [Nat.succ_eq_add_one, centerMultiplier, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
      ← Nat.add_assoc, pow_succ t (k+j), pow_add t k j]
    field_simp [ht.ne', Hspeed, show (j : ℝ)+1 ≠ 0 by positivity]
    ring

private theorem derivative_germ_right {f g : ℝ → ℝ} (h : f =ᶠ[𝓝[>] 0] g) :
    deriv f =ᶠ[𝓝[>] 0] deriv g := by
  have hs := eventually_nhds_nhdsWithin.mpr h
  filter_upwards [nhdsWithin_le_nhds hs, self_mem_nhdsWithin] with t ht htpos
  have hn : Ioi (0 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds htpos
  exact (show f =ᶠ[𝓝 t] g by simpa [nhdsWithin_eq_nhds.mpr hn] using ht).deriv_eq

theorem normalizedIterate_analytic {H U : ℝ → ℝ} (hH : AnalyticAt ℝ H 0)
    (hU : AnalyticAt ℝ U 0) (e : ℕ) (E : ℝ) (s : ℕ) :
    AnalyticAt ℝ (normalizedIterate e E H U s) 0 := by
  obtain ⟨h,hh⟩ := exists_represents hH
  obtain ⟨u,hu⟩ := exists_represents hU
  exact (represents_iterated e E hh hu s).analyticAt

/-- Conjugation of the actual characteristic derivative by the base power on
the positive ramified ray. A base exponent `k/e` is permitted. -/
theorem along_center_normalization {B U : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (hU : AnalyticAt ℝ U 0) (e : ℕ) (he : 0 < e) (k : ℕ) (c : ℝ)
    (s : ℕ) (hs : e*s ≤ k) :
    abscissaDerivative (characteristicAbscissa e c B) (fun t => t^k * U t) s =ᶠ[𝓝[>] 0]
      (fun t => t^(k-e*s) * normalizedIterate e ((k:ℝ)/e) (centerMultiplier e c B) U s t) := by
  induction s with
  | zero => simp [abscissaDerivative, normalizedIterate]
  | succ s ih =>
    have hsk : e*s ≤ k := (Nat.mul_le_mul_left e (Nat.le_succ s)).trans hs
    let V := normalizedIterate e ((k:ℝ)/e) (centerMultiplier e c B) U s
    have hV : AnalyticAt ℝ V 0 := normalizedIterate_analytic (centerMultiplier_analytic hB e c).1 hU _ _ _
    have diff := derivative_germ_right (ih hsk)
    have hk : k-e*s = k-e*(s+1)+e := by rw [Nat.mul_succ] at *; omega
    have hk' : ((k - e*(s+1)+e : ℕ) : ℝ)/e = (k:ℝ)/e-s := by
      rw [← hk, Nat.cast_sub hsk, Nat.cast_mul]
      field_simp [show (e : ℝ) ≠ 0 by exact_mod_cast he.ne']
    filter_upwards [diff, nhdsWithin_le_nhds hB.eventually_analyticAt,
      nhdsWithin_le_nhds hV.eventually_analyticAt, self_mem_nhdsWithin] with t hd hb hv hpos
    change _ / _ = _
    rw [hd]
    change deriv (fun z => z^(k-e*s)*V z) t / _ = _
    rw [hk, power_step hb.differentiableAt hv.differentiableAt hpos e he _ c, hk']
    rfl

theorem abscissa_regular {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0)
    (e : ℕ) (he : 0 < e) (c : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (characteristicAbscissa e c B) t ∧
      deriv (characteristicAbscissa e c B) t ≠ 0 := by
  have speed := centerSpeed_analytic hB e c
  have hzero : centerSpeed e c B 0 ≠ 0 := by simp [centerSpeed]
  filter_upwards [nhdsWithin_le_nhds (speed.continuousAt.eventually_ne hzero),
    nhdsWithin_le_nhds hB.eventually_analyticAt, self_mem_nhdsWithin] with t ht hb hpos
  have hD := characteristicAbscissa_derivative hb.differentiableAt e he c
  refine ⟨hD.differentiableAt, ?_⟩
  rw [hD.deriv]
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast he.ne') (pow_ne_zero _ (ne_of_gt hpos))) ht

/-- Division by the derivative of the characteristic abscissa recovers the
ordinary derivatives of a characteristic profile at regular points. -/
theorem abscissaDerivative_profile {q φ f : ℝ → ℝ} (hfun : f =ᶠ[𝓝[>] 0] (φ ∘ q))
    (hq : ∀ᶠ t in 𝓝[>] (0:ℝ), DifferentiableAt ℝ q t ∧ deriv q t ≠ 0)
    (hφ : ∀ᶠ t in 𝓝[>] (0:ℝ), AnalyticAt ℝ φ (q t)) (s : ℕ) :
    abscissaDerivative q f s =ᶠ[𝓝[>] 0] (iteratedDeriv s φ ∘ q) := by
  induction s with
  | zero => simpa [abscissaDerivative] using hfun
  | succ s ih =>
    filter_upwards [derivative_germ_right ih, hq, hφ] with t hh ht hp
    have hA : AnalyticAt ℝ (iteratedDeriv s φ) (q t) := by
      rw [iteratedDeriv_eq_iterate]
      exact hp.iterated_deriv _
    change deriv (abscissaDerivative q f s) t / deriv q t = _
    rw [hh, (hA.differentiableAt.hasDerivAt.comp t ht.1.hasDerivAt).deriv,
      mul_div_cancel_right₀ _ ht.2, iteratedDeriv_succ]
    rfl

/-- All unnormalized ordinary abscissa trace equations hold along the moving
center with the prescribed normalized analytic data. -/
theorem moving_trace_exact {d r e : ℕ} (hr : r ≤ d) (he : 0 < e)
    (v weights : Fin d → ℝ) (hv : Function.Injective v) (hw : ∀ i, 0 < weights i)
    (order : Fin d → ℕ) (S k : ℕ) (horder : ∀ i, order i ≤ S) (hk : e*S ≤ k)
    {B : ℝ → ℝ} (hB : AnalyticAt ℝ B 0) (F : Fin d → ℝ → ℝ)
    (hF : ∀ i, AnalyticAt ℝ (F i) 0) :
    ∃ U : Fin d → ℝ → ℝ, (∀ i, AnalyticAt ℝ (U i) 0) ∧ ∀ row,
      (fun t => ∑ i, characteristicMatrix v weights r row i *
        abscissaDerivative (characteristicAbscissa e (v i) B) (fun z => z^k*U i z) (order row) t)
        =ᶠ[𝓝[>] 0] (fun t => t^(k-e*order row) * F row t) := by
  let H := fun i => centerMultiplier e (v i) B
  have hk' (i : Fin d) : e*order i ≤ k := (Nat.mul_le_mul_left e (horder i)).trans hk
  have ho (i : Fin d) : (order i : ℝ) ≤ (k : ℝ)/e := by
    rw [le_div_iff₀ (by exact_mod_cast he : (0:ℝ) < e), mul_comm]
    exact_mod_cast hk' i
  obtain ⟨U, hu, rows⟩ := analytic_mixed_trace hr he v weights hv hw order S horder
    ((k:ℝ)/e) ho H F (fun i => (centerMultiplier_analytic hB e _).1)
    (fun i => (centerMultiplier_analytic hB e _).2) hF
  refine ⟨U,hu,fun row => ?_⟩
  have hterms := eventually_all.mpr (fun i => along_center_normalization hB (hu i)
    e he k (v i) (order row) (hk' row))
  filter_upwards [hterms, nhdsWithin_le_nhds (rows row)] with t ht hr'
  calc
    _ = ∑ i, t^(k-e*order row) * (characteristicMatrix v weights r row i *
        normalizedIterate e ((k:ℝ)/e) (H i) (U i) (order row) t) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [ht i]

      ring
    _ = _ := by rw [← Finset.mul_sum]; exact congrArg (fun z => t^(k-e*order row)*z) hr'

end
end MixedLoewner.RamifiedTrace
