import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! # Confinement of small real zeros by the reciprocal scaling chart

If a family has a nonvanishing normalized profile on the chart
`(ε,x)=(tx,x)` near `(t,x)=(0,0)`, no small zero can escape to infinity
in the ordinary scaled coordinate `x/ε`. This is the real-variable
leading-term argument behind the two-disk confinement step.
-/
namespace MixedLoewner.Analytic
open Filter
open scoped Topology

/-- A nonzero continuous reciprocal profile gives a uniform linear bound
on every sufficiently small real zero of the actual family. -/
theorem reciprocal_chart_zero_confinement_of_punctured_chart {F : ℝ → ℝ → ℝ}
    {H : ℝ × ℝ → ℝ} {m : ℕ}
    (hH : ContinuousAt H (0, 0)) (hH0 : H (0, 0) ≠ 0)
    (chart : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      p.2 ≠ 0 → F (p.1 * p.2) p.2 = p.2 ^ m * H p) :
    ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, 0 < M ∧
      ∀ ε x : ℝ, ε ≠ 0 → |x| < r → F ε x = 0 → |x| < M * |ε| := by
  obtain ⟨δ, hδ, all⟩ := Metric.eventually_nhds_iff.mp
    (chart.and (hH.eventually_ne hH0))
  refine ⟨δ / 2, by positivity, 2 / δ, by positivity, ?_⟩
  intro ε x hε hx hz
  by_contra hbound
  have hbound' : (2 / δ) * |ε| ≤ |x| := le_of_not_gt hbound
  have hxpos : 0 < |x| := lt_of_lt_of_le (mul_pos (by positivity) (abs_pos.mpr hε)) hbound'
  have hxne : x ≠ 0 := abs_pos.mp hxpos
  have ht : |ε / x| < δ := by
    rw [abs_div, div_lt_iff₀ hxpos]
    have hscaled : 2 * |ε| ≤ δ * |x| := by
      have := (mul_le_mul_of_nonneg_left hbound' hδ.le)
      field_simp at this
      nlinarith
    nlinarith [abs_pos.mpr hε]
  have near : dist (ε / x, x) ((0 : ℝ), (0 : ℝ)) < δ := by
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
    exact ⟨ht, by linarith⟩
  obtain ⟨identity0, nonzero⟩ := all near
  have identity := identity0 hxne
  have productzero : x ^ m * H (ε / x, x) = 0 := by
    change F (ε / x * x) x = x ^ m * H (ε / x, x) at identity
    rw [div_mul_cancel₀ ε hxne, hz] at identity
    exact identity.symm
  exact (mul_ne_zero (pow_ne_zero m hxne) nonzero) productzero

/-- Version with an identity on the whole reciprocal germ. -/
theorem reciprocal_chart_zero_confinement {F : ℝ → ℝ → ℝ}
    {H : ℝ × ℝ → ℝ} {m : ℕ}
    (hH : ContinuousAt H (0, 0)) (hH0 : H (0, 0) ≠ 0)
    (chart : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      F (p.1 * p.2) p.2 = p.2 ^ m * H p) :
    ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, 0 < M ∧
      ∀ ε x : ℝ, ε ≠ 0 → |x| < r → F ε x = 0 → |x| < M * |ε| :=
  reciprocal_chart_zero_confinement_of_punctured_chart hH hH0
    (chart.mono fun _ h _ => h)

/-- The same confinement with a radius below any prescribed positive
bound and a scaling constant at least one. -/
theorem reciprocal_chart_zero_confinement_below {F : ℝ → ℝ → ℝ}
    {H : ℝ × ℝ → ℝ} {m : ℕ}
    (hH : ContinuousAt H (0, 0)) (hH0 : H (0, 0) ≠ 0)
    (chart : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      F (p.1 * p.2) p.2 = p.2 ^ m * H p)
    (rmax : ℝ) (hrmax : 0 < rmax) :
    ∃ r : ℝ, 0 < r ∧ r < rmax ∧ ∃ M : ℝ, 1 ≤ M ∧
      ∀ ε x : ℝ, ε ≠ 0 → |x| < r → F ε x = 0 → |x| < M * |ε| := by
  obtain ⟨r, hr, M, hM, confine⟩ := reciprocal_chart_zero_confinement hH hH0 chart
  refine ⟨min r rmax / 2, by positivity, ?_, max M 1, le_max_right _ _, ?_⟩
  · have := min_le_right r rmax
    linarith
  · intro ε x hε hx hz
    have hxr : |x| < r := by have := min_le_left r rmax; linarith
    exact (confine ε x hε hxr hz).trans_le
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg ε))

end MixedLoewner.Analytic
