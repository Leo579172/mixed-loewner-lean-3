import MixedLoewner.AngularJetChange

/-! Smooth jet substitution, including the smooth cutoff perturbations used
in the weighted relative Rolle proof. -/

noncomputable section
open Finset
open scoped Topology ContDiff

namespace MixedLoewner.AngularSubresultant
open private changeJet_sum from MixedLoewner.AngularJetChange

theorem changeJet_smooth {g τ : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hτ : ContDiff ℝ ∞ τ) (m i : ℕ) :
    ContDiff ℝ ∞ (changeJet g τ m i) := by
  induction m generalizing i with
  | zero => cases i <;> first | exact hg | exact contDiff_const
  | succ m ih =>
    cases i with
    | zero => exact (contDiff_infty_iff_deriv.mp (ih 0)).2
    | succ i =>
      exact ((contDiff_infty_iff_deriv.mp (ih (i+1))).2).add
        (((contDiff_infty_iff_deriv.mp hτ).2).mul (ih i))

/-- Exact triangular jet substitution for globally smooth functions. -/
theorem smooth_iterated_coordinate_product {g τ f : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hτ : ContDiff ℝ ∞ τ) (hf : ContDiff ℝ ∞ f)
    (m : ℕ) (x : ℝ) :
    iteratedDeriv m (fun z => g z * f (τ z)) x =
      ∑ i ∈ range (m+1), changeJet g τ m i x * iteratedDeriv i f (τ x) := by
  induction m generalizing x with
  | zero => simp [changeJet]
  | succ m ih =>
    have he : iteratedDeriv m (fun z => g z * f (τ z)) = fun z =>
        ∑ i ∈ range (m+1), changeJet g τ m i z * iteratedDeriv i f (τ z) := funext ih
    have hif (i : ℕ) : Differentiable ℝ (iteratedDeriv i f) :=
      hf.differentiable_iteratedDeriv i (by exact_mod_cast ENat.coe_lt_top i)
    have hd := (HasDerivAt.sum (u := range (m+1)) fun i _ =>
      ((changeJet_smooth hg hτ m i).differentiable (by simp) x).hasDerivAt.mul
        (((hif i) (τ x)).hasDerivAt.comp x
          ((hτ.differentiable (by simp)) x).hasDerivAt)).deriv
    rw [iteratedDeriv_succ, he, changeJet_sum]
    convert hd.trans (Finset.sum_add_distrib ..) using 1
    simp only [Function.comp_apply, iteratedDeriv_succ]

end MixedLoewner.AngularSubresultant
