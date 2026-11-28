import Mathlib.Analysis.Analytic.CPolynomialDef

/-! Finite Taylor jets of maps between real normed spaces. -/

open Asymptotics Filter
open scoped Topology

namespace MixedLoewner.PowerSeriesJet

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The coefficient maps of the Taylor polynomial of orders strictly below `n`. -/
noncomputable def truncate (p : FormalMultilinearSeries ℝ E F) (n : ℕ) :
    FormalMultilinearSeries ℝ E F := fun k => if k < n then p k else 0

theorem partialSum_eq_of_coeff_eq {p q : FormalMultilinearSeries ℝ E F} {n : ℕ}
    (h : ∀ k < n, p k = q k) : p.partialSum n = q.partialSum n := by
  funext x
  apply Finset.sum_congr rfl
  intro k hk
  rw [h k (Finset.mem_range.mp hk)]

/-- Finite Taylor truncation realizes its specified coefficient maps at the origin. -/
theorem hasFPowerSeriesAt_partialSum (p : FormalMultilinearSeries ℝ E F) (n : ℕ) :
    HasFPowerSeriesAt (p.partialSum n) (truncate p n) 0 := by
  let q := truncate p n
  have hlarge : ∀ k, n ≤ k → q k = 0 := fun k h => by simp [q, truncate, not_lt.mpr h]
  have hsum : q.sum = p.partialSum n := by
    have heq : q.partialSum n = p.partialSum n :=
      partialSum_eq_of_coeff_eq fun k hk => by simp [q, truncate, hk]
    funext x
    rw [q.sum_of_finite hlarge, heq]
  rw [← hsum]
  exact (q.hasFiniteFPowerSeriesOnBall_of_finite hlarge).toHasFPowerSeriesOnBall.hasFPowerSeriesAt

/-- Agreement through degree `a` fixes the central value and controls the error uniformly
by the next power of the distance to the origin. -/
theorem sameJet {f g : E → F} {p q : FormalMultilinearSeries ℝ E F} {a : ℕ}
    (hf : HasFPowerSeriesAt f p 0) (hg : HasFPowerSeriesAt g q 0)
    (hcoeff : ∀ k < a + 1, p k = q k) :
    f 0 = g 0 ∧ (fun x => f x - g x) =O[𝓝 0] (fun x : E => ‖x‖ ^ (a + 1)) := by
  constructor
  · rw [← hf.coeff_zero (fun _ => 0), ← hg.coeff_zero (fun _ => 0),
      hcoeff 0 (Nat.zero_lt_succ a)]
  · have hs := partialSum_eq_of_coeff_eq hcoeff
    have h₁ := hf.isBigO_sub_partialSum_pow (a + 1)
    have h₂ := hg.isBigO_sub_partialSum_pow (a + 1)
    simp only [zero_add, hs] at h₁ h₂
    simpa only [Pi.sub_apply, sub_sub_sub_cancel_right] using h₁.sub h₂

end MixedLoewner.PowerSeriesJet
