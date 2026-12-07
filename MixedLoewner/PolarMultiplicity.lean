import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic

/-!
# Multiplicity in the real polar-derivative reduction

The algebraic step in Lemma 6.2(d): the operator
`P ↦ (X-c) P' - m P` preserves the order at `c` provided that order is
not `m`.  This includes order zero and does not need an asymptotic expansion.
-/
noncomputable section
open Polynomial
namespace MixedLoewner.KernelMoment

/-- Euler's identity for a power of a real linear factor. -/
theorem linearFactor_mul_derivative_pow (c : ℝ) (k : ℕ) :
    (X-C c)*((X-C c)^k).derivative = C (k : ℝ)*(X-C c)^k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [derivative_X_sub_C_pow]
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]
    ring

/-- A direct factorization of the real polar derivative. -/
theorem polar_factorization (c : ℝ) (k m : ℕ) (R : ℝ[X]) :
    (X-C c)*((X-C c)^k*R).derivative - C (m : ℝ)*((X-C c)^k*R) =
      (X-C c)^k * (C ((k : ℝ)-(m : ℝ))*R+(X-C c)*R.derivative) := by
  rw [derivative_mul]
  calc
    _ = ((X-C c)*((X-C c)^k).derivative)*R +
        (X-C c)^k*((X-C c)*R.derivative)-
        (X-C c)^k*(C (m : ℝ)*R) := by ring
    _ = _ := by rw [linearFactor_mul_derivative_pow, map_sub]; ring

/-- Both nonvanishing and exact preservation of multiplicity in the induction
step, including the case that `c` is not a root of `P`. -/
theorem polar_ne_zero_and_rootMultiplicity (P : ℝ[X]) (hp : P ≠ 0)
    (c : ℝ) (m : ℕ) (hm : P.rootMultiplicity c ≠ m) :
    (X-C c)*P.derivative-C (m : ℝ)*P ≠ 0 ∧
      ((X-C c)*P.derivative-C (m : ℝ)*P).rootMultiplicity c =
        P.rootMultiplicity c := by
  obtain ⟨R,hR,hnR⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp c
  have hv : R.eval c ≠ 0 := by simpa only [dvd_iff_isRoot, IsRoot] using hnR
  let k := P.rootMultiplicity c
  let S : ℝ[X] := C ((k : ℝ)-(m : ℝ))*R+(X-C c)*R.derivative
  have hs : S.eval c ≠ 0 := by
    change (C ((k : ℝ)-(m : ℝ))*R+(X-C c)*R.derivative).eval c ≠ 0
    simp only [eval_add,eval_mul,eval_C,eval_sub,eval_X,sub_self,zero_mul,add_zero]
    apply mul_ne_zero _ hv
    apply sub_ne_zero.mpr
    exact_mod_cast hm
  have hs0 : S ≠ 0 := fun h => hs (by simp [h])
  have he : (X-C c)*P.derivative-C (m : ℝ)*P = (X-C c)^k*S := by
    conv_lhs => rw [hR]
    exact polar_factorization c k m R
  have hne : (X-C c)^k*S ≠ 0 := mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero c)) hs0
  refine ⟨he.trans_ne hne, ?_⟩
  rw [he,rootMultiplicity_mul hne,rootMultiplicity_X_sub_C_pow,
    rootMultiplicity_eq_zero (show ¬S.IsRoot c from hs),add_zero]

/-- The root-order bound required in Lemma 6.2(d) is stronger than the sole
algebraic requirement for preservation of multiplicity. -/
theorem polar_rootMultiplicity_of_lt (P : ℝ[X]) (hp : P ≠ 0)
    (c : ℝ) (m : ℕ) (hm : P.rootMultiplicity c < m) :
    (X-C c)*P.derivative-C (m : ℝ)*P ≠ 0 ∧
      ((X-C c)*P.derivative-C (m : ℝ)*P).rootMultiplicity c =
        P.rootMultiplicity c :=
  polar_ne_zero_and_rootMultiplicity P hp c m (Nat.ne_of_lt hm)

end MixedLoewner.KernelMoment
