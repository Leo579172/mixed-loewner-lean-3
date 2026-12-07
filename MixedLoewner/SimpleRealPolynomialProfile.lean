import MixedLoewner.PolynomialSimpleRolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Finite simple real-root data for the explicit monic polynomial model. -/
noncomputable section
namespace MixedLoewner.PolynomialModel
open Polynomial Finset
open scoped BigOperators

/-- Multiplicity one is the nonzero-derivative condition used by the
analytic implicit-function theorem. -/
theorem derivative_eval_ne_zero_of_multiplicity_one {P : ℝ[X]} (hP : P ≠ 0)
    {x : ℝ} (hx : P.eval x = 0) (hm : P.rootMultiplicity x = 1) :
    P.derivative.eval x ≠ 0 := by
  intro hd
  have ht := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hP).mpr ⟨hx, hd⟩
  omega

/-- All real roots of a nonzero polynomial form a finite set contained
strictly inside a positive symmetric interval. -/
theorem polynomial_real_root_profile (P : ℝ[X]) (hP : P ≠ 0) :
    ∃ L : ℝ, 0 < L ∧ ∃ Z : Finset ℝ,
      Z = P.roots.toFinset ∧ (∀ x, x ∈ Z ↔ P.eval x = 0) ∧
      ∀ x ∈ Z, |x| < L := by
  classical
  let Z := P.roots.toFinset
  let L := 1 + ∑ x ∈ Z, |x|
  have hn : 0 ≤ ∑ x ∈ Z, |x| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨L, by dsimp [L]; linarith, Z, rfl, ?_, ?_⟩
  · intro x
    exact Multiset.mem_toFinset.trans (Polynomial.mem_roots hP)
  · intro x hx
    have hs : |x| ≤ ∑ y ∈ Z, |y| := Finset.single_le_sum (fun _ _ => abs_nonneg _) hx
    dsimp [L]
    linarith

/-- The low-multiplicity model with exactly `m` distinct simple real roots,
including the finite root set and a compact interval containing it. -/
theorem exists_simple_real_polynomial_profile (m : ℕ) :
    ∃ P : ℝ[X], P.Monic ∧ P.natDegree = m ∧
      ∃ L : ℝ, 0 < L ∧ ∃ Z : Finset ℝ,
        Z.card = m ∧ (∀ x, x ∈ Z ↔ P.eval x = 0) ∧
        (∀ x ∈ Z, |x| < L) ∧ ∀ x ∈ Z, deriv P.eval x ≠ 0 := by
  obtain ⟨P, hP, hd, models⟩ := KernelMoment.exists_monic_real_simple_derivatives m
  obtain ⟨L, hL, Z, hZ, hz, hin⟩ := polynomial_real_root_profile P hP.ne_zero
  have model := models 0 (Nat.zero_le m)
  simp only [Function.iterate_zero_apply, Nat.sub_zero] at model
  refine ⟨P, hP, hd, L, hL, Z, ?_, hz, hin, ?_⟩
  · rw [hZ, Multiset.toFinset_card_of_nodup model.2.1, model.1]
  · intro x hx
    rw [(P.hasDerivAt x).deriv]
    exact derivative_eval_ne_zero_of_multiplicity_one hP.ne_zero ((hz x).mp hx)
      (model.2.2 x ((hz x).mp hx))

end MixedLoewner.PolynomialModel
