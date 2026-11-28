import MixedLoewner.Analytic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Tactic.Ring

/-! Effect of the actual Wirtinger factors on holomorphic plus antiholomorphic
monomials. The coefficient recurrence keeps the output degree explicit. -/

noncomputable section
open Complex
open scoped ComplexConjugate

namespace MixedLoewner.Analytic

/-- A holomorphic term and a conjugate holomorphic term have independent
Wirtinger derivatives. No analyticity of an arbitrary input is assumed here. -/
theorem factor_holo_add_conj {f g : ℂ → ℂ} {u v z : ℂ}
    (hf : HasDerivAt f u z) (hg : HasDerivAt g v z) (β : ℂ) :
    factor β (fun w => f w + conj (g w)) z = u + β * conj v := by
  have h₁ := hf.hasFDerivAt.restrictScalars ℝ
  have h₂ := hg.hasFDerivAt.restrictScalars ℝ
  have hc : HasFDerivAt (fun w => conj (g w)) _ z :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).comp z h₂
  have hd := (h₁.add hc).fderiv
  unfold factor dz dbar
  rw [hd]
  simp [ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring_nf
  simp [Complex.I_sq]
  ring

def harmonicModes (n : ℕ) (a b z : ℂ) : ℂ :=
  a * z ^ n + b * (conj z) ^ n

theorem factor_harmonicModes (β a b : ℂ) (n : ℕ) :
    factor β (harmonicModes (n + 1) a b) =
      harmonicModes n (a * (n + 1 : ℕ)) (β * b * (n + 1 : ℕ)) := by
  funext z
  have hm : harmonicModes (n+1) a b =
      (fun w : ℂ => a * w^(n+1) + conj (conj b * w^(n+1))) := by
    funext w
    simp [harmonicModes]
  rw [hm, factor_holo_add_conj ((hasDerivAt_pow (n+1) z).const_mul a)
    ((hasDerivAt_pow (n+1) z).const_mul (conj b))]
  simp [harmonicModes]
  ring

/-- Product of the integers from k+1 through k+d. -/
def derivMult : ℕ → ℕ → ℕ
  | _, 0 => 1
  | k, d+1 => (k+1) * derivMult (k+1) d

theorem derivMult_pos (k d : ℕ) : 0 < derivMult k d := by
  induction d generalizing k with
  | zero => exact Nat.zero_lt_one
  | succ d ih => exact Nat.mul_pos (Nat.zero_lt_succ k) (ih (k+1))

/-- The calculus formula holds for all lists, including repeated complex factors. -/
theorem mixed_harmonicModes (bs : List ℂ) (k : ℕ) (a b : ℂ) :
    mixed bs (harmonicModes (k+bs.length) a b) =
      harmonicModes k (a * derivMult k bs.length) (bs.prod * b * derivMult k bs.length) := by
  induction bs generalizing k with
  | nil => simp [mixed, derivMult]
  | cons β bs ih =>
    have he : k + (β :: bs).length = (k+1) + bs.length := by simp; omega
    rw [he, mixed, ih, factor_harmonicModes]
    apply congrArg₂ (harmonicModes k) <;> simp [derivMult, Nat.cast_mul] <;> ring

/-- Closed formula for the genuine mixed derivative of the real harmonic input. -/
theorem mixed_re_pow (bs : List ℂ) (k : ℕ) (z : ℂ) :
    mixed bs (fun w : ℂ => (((w^(k+bs.length)).re : ℝ) : ℂ)) z =
      (derivMult k bs.length / 2 : ℂ) * (z^k + bs.prod * (conj z)^k) := by
  have h : (fun w : ℂ => (((w^(k+bs.length)).re : ℝ) : ℂ)) =
      harmonicModes (k+bs.length) (1/2) (1/2) := by
    funext w
    rw [Complex.re_eq_add_conj]
    simp [harmonicModes]
    ring
  rw [h, mixed_harmonicModes]
  unfold harmonicModes
  ring

end MixedLoewner.Analytic
