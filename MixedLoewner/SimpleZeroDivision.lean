import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Division by a function with simple zeros

The quotient in the kernel-reduction step of relative Rolle is filled in by
the derivative ratio at the zeros of the divisor. Analytic regularity is
proved from divided differences; it is not assumed as part of the quotient.
-/

noncomputable section
open Filter
open scoped Topology

namespace MixedLoewner.Analytic

/-- The removable extension of `f / ρ` at the simple zeros of `ρ`. -/
def simpleZeroQuotient (f ρ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if ρ t = 0 then deriv f t / deriv ρ t else f t / ρ t

theorem simpleZeroQuotient_mul (f ρ : ℝ → ℝ)
    (hvanish : ∀ t, ρ t = 0 → f t = 0) (t : ℝ) :
    ρ t * simpleZeroQuotient f ρ t = f t := by
  unfold simpleZeroQuotient
  split_ifs with ht
  · simp [ht, hvanish t ht]
  · exact mul_div_cancel₀ _ ht

/-- The quotient extends analytically through every simple zero. -/
theorem simpleZeroQuotient_analyticAt (f ρ : ℝ → ℝ) {t : ℝ}
    (hf : AnalyticAt ℝ f t) (hρ : AnalyticAt ℝ ρ t)
    (hvanish : ρ t = 0 → f t = 0)
    (hsimple : ρ t = 0 → deriv ρ t ≠ 0) :
    AnalyticAt ℝ (simpleZeroQuotient f ρ) t := by
  by_cases hz : ρ t = 0
  · have hfz : f t = 0 := hvanish hz
    obtain ⟨pf, hpf⟩ := hf
    obtain ⟨pρ, hpρ⟩ := hρ
    have hfd := hpf.has_fpower_series_dslope_fslope.analyticAt
    have hρd := hpρ.has_fpower_series_dslope_fslope.analyticAt
    have hdn : dslope ρ t t ≠ 0 := by simpa [dslope_same] using hsimple hz
    apply (hfd.div hρd hdn).congr
    filter_upwards [hρd.continuousAt.eventually_ne hdn] with y hy
    have hfe : f y = (y - t) * dslope f t y := by
      simpa only [smul_eq_mul, hfz, sub_zero] using (sub_smul_dslope f t y).symm
    have hρe : ρ y = (y - t) * dslope ρ t y := by
      simpa only [smul_eq_mul, hz, sub_zero] using (sub_smul_dslope ρ t y).symm
    by_cases hzy : ρ y = 0
    · have hyt : y = t := by
        have hp : (y-t) * dslope ρ t y = 0 := hρe.symm.trans hzy
        exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hy)
      subst y
      simp [simpleZeroQuotient, hz, dslope_same]
    · have hyt : y - t ≠ 0 := by
        intro hh
        have eq := sub_eq_zero.mp hh
        exact hzy (eq ▸ hz)
      rw [simpleZeroQuotient, if_neg hzy, hfe, hρe,
        mul_div_mul_left _ _ hyt]
      rfl
  · apply (hf.div hρ hz).congr
    filter_upwards [hρ.continuousAt.eventually_ne hz] with y hy
    simp [simpleZeroQuotient, hy]

end MixedLoewner.Analytic
