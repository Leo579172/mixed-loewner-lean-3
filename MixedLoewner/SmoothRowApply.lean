import MixedLoewner.SmoothJetChange

/-! Evaluation and prolongation of analytic coefficient rows on smooth
inputs. This includes the smooth perturbations used by weighted Rolle. -/

noncomputable section
open Finset
open scoped ContDiff

namespace MixedLoewner.AngularSubresultant

theorem applyRow_differentiableAt_smooth (d : ℕ) {q : Row} {f : ℝ → ℝ} {t : ℝ}
    (hq : RegularAt q t) (hf : ContDiff ℝ ∞ f) :
    DifferentiableAt ℝ (applyRow d q f) t := by
  apply DifferentiableAt.sum
  intro j _
  have hfd : ContDiff ℝ ∞ (iteratedDeriv (d-j) f) := by
    rw [iteratedDeriv_eq_iterate]
    exact hf.iterate_deriv (d-j)
  exact (hq j).differentiableAt.mul
    ((hfd.differentiable (by simp)) t)

theorem applyRow_prolong_smooth_at (d : ℕ) {q : Row} {f : ℝ → ℝ} {t : ℝ}
    (hq : RegularAt q t) (hb : Bounded q d) (hf : ContDiff ℝ ∞ f) :
    applyRow (d+1) (prolong q) f t = deriv (applyRow d q f) t := by
  let A (j : ℕ) := q j t * iteratedDeriv (d+1-j) f t
  let B (j : ℕ) := deriv (q j) t * iteratedDeriv (d-j) f t
  have H (j : ℕ) (hj : j ∈ range (d+1)) : HasDerivAt
      (fun x => q j x * iteratedDeriv (d-j) f x) (B j + A j) t := by
    have hdeg : d+1-j=(d-j)+1 := by have := mem_range.mp hj; omega
    have hfd' : ContDiff ℝ ∞ (iteratedDeriv (d-j) f) := by
      rw [iteratedDeriv_eq_iterate]
      exact hf.iterate_deriv (d-j)
    have hfd := (hfd'.differentiable (by simp)) t
    simpa only [A, B, hdeg, iteratedDeriv_succ] using
      (hq j).differentiableAt.hasDerivAt.mul hfd.hasDerivAt
  have hd := (HasDerivAt.sum (u := range (d+1)) H).deriv
  change _ = deriv (fun x => ∑ j ∈ range (d+1), q j x * iteratedDeriv (d-j) f x) t
  rw [hd, Finset.sum_add_distrib, applyRow, Finset.sum_range_succ']
  have hentry (j : ℕ) : prolong q (j+1) t * iteratedDeriv (d+1-(j+1)) f t = A (j+1) + B j := by
    simp [A, B, prolong, add_mul]
  simp_rw [hentry]
  rw [Finset.sum_add_distrib]
  have hsum : (∑ j ∈ range (d+1), A (j+1)) + A 0 = ∑ j ∈ range (d+1), A j := by
    rw [← Finset.sum_range_succ', Finset.sum_range_succ]
    simp [A, hb (d+1) (by omega)]
  change _ + A 0 = _
  linarith

end MixedLoewner.AngularSubresultant
