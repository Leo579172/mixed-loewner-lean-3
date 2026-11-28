import MixedLoewner.RegularFiberFactorization

/-! # Counting orientation by the two Wirtinger derivatives -/
noncomputable section
open Complex Filter Set Metric
open scoped Topology BigOperators
namespace MixedLoewner.Analytic

/-- The sign of the real differential is decided by the two actual Wirtinger
derivative magnitudes. With Lean's total derivative this identity holds at
every point. -/
theorem fderiv_det_eq_wirtinger_norms (f : ℂ→ℂ) (a : ℂ) :
    (fderiv ℝ f a).det = ‖dz f a‖^2-‖dbar f a‖^2 := by
  simpa only [dz,dbar,ContinuousLinearMap.fderiv] using realLinear_det_wirtinger (fderiv ℝ f a)

/-- A regular fiber's signed mass is the difference of two ordinary finite
cardinalities, determined by the direction of the strict Wirtinger inequality. -/
theorem signedJacobian_sum_eq_wirtinger_cards (f : ℂ→ℂ) (S : Finset ℂ)
    (reg : ∀ a∈S, (fderiv ℝ f a).det≠0) :
    (∑ a∈S, if 0 < (fderiv ℝ f a).det then (1:ℤ) else -1) =
      ((S.filter (fun a=>‖dbar f a‖<‖dz f a‖)).card:ℤ) -
      ((S.filter (fun a=>‖dz f a‖<‖dbar f a‖)).card:ℤ) := by
  classical
  rw [Finset.card_filter,Finset.card_filter]
  push_cast
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  have h := reg a ha
  rw [fderiv_det_eq_wirtinger_norms] at h ⊢
  by_cases hp : ‖dbar f a‖<‖dz f a‖
  · have hs : 0 < ‖dz f a‖^2-‖dbar f a‖^2 := by
      nlinarith [sq_nonneg (‖dz f a‖-‖dbar f a‖),sq_lt_sq' (by linarith [norm_nonneg (dbar f a)]) hp]
    simp [hs,hp,not_lt.mpr hp.le]
  · have hn : ‖dz f a‖<‖dbar f a‖ := lt_of_le_of_ne (not_lt.mp hp) (by
      intro e
      exact h (by rw [e,sub_self]))
    have hs : ¬0 < ‖dz f a‖^2-‖dbar f a‖^2 := by
      nlinarith [sq_lt_sq' (by linarith [norm_nonneg (dz f a)]) hn]
    simp [hs,hp,hn]

end MixedLoewner.Analytic
