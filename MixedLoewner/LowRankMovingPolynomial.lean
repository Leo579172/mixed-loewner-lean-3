import MixedLoewner.LowRankCoefficient
import MixedLoewner.MovingCutoffPolynomial

/-! # Comparison polynomials for the retained-rank drift induction

The inherited companion term is unchanged. The input multiplier is
computed at `d+R+(h+(k+1)δ)/e`, with its rank-dependent positive bound.
-/
noncomputable section
open Polynomial Complex Filter Set
open scoped Topology BigOperators Polynomial
namespace MixedLoewner.RamifiedTrace
open Characteristic

def cutoffInputScale_lowRank {d : ℕ} (R : ℕ) (k : Fin d) (hkR : k.val≤R) (e δ h n : ℕ) (v w : Fin d → ℝ)
    (hv : Function.Injective v) (hw : ∀ i,0<w i) : ℝ :=
  correctedRankCoefficient_lowRank R k hkR e δ h n v w hv hw 1 0

theorem cutoffInputScale_lowRank_nonneg {d : ℕ} (R : ℕ) (k : Fin d) (hkR : k.val≤R) (e δ h n : ℕ) (v w : Fin d → ℝ)
    (hv : Function.Injective v) (hw : ∀ i,0<w i) :
    0≤cutoffInputScale_lowRank R k hkR e δ h n v w hv hw := by
  unfold cutoffInputScale_lowRank correctedRankCoefficient_lowRank
  dsimp only
  simp only [ite_self,add_zero,mul_one]
  split
  · exact (inputMultiplier_lowRank_pos _ _ _ _ _ _ _).le
  · exact le_rfl

theorem cutoffInputScale_lowRank_pos_iff {d : ℕ} (R : ℕ) (k : Fin d) (hkR : k.val≤R) (e δ h n : ℕ) (v w : Fin d → ℝ)
    (hv : Function.Injective v) (hw : ∀ i,0<w i) :
    0<cutoffInputScale_lowRank R k hkR e δ h n v w hv hw ↔ h+(k.val+1)*δ≤n := by
  unfold cutoffInputScale_lowRank correctedRankCoefficient_lowRank
  dsimp only
  simp only [ite_self,add_zero,mul_one]
  split <;> rename_i he
  · simp [he,inputMultiplier_lowRank_pos]
  · simp [he]

/-- The entire next comparison, retaining both terms at equality of weights. -/
def movingCutoffPolynomial_lowRank {d : ℕ} (R : ℕ) (k : Fin d) (hkR : k.val≤R) (e δ h n : ℕ) (v w : Fin d→ℝ)
    (hv : Function.Injective v) (hw : ∀ i,0<w i) (F Q : ℝ[X]) : ℝ[X] :=
  C (cutoffInputScale_lowRank R k hkR e δ h n v w hv hw) * (derivative^[d-1-k.val]) F +
    (if n≤h+(k.val+1)*δ then (derivative^[k.val]) Q else 0)

theorem movingCutoffPolynomial_lowRank_eval {d : ℕ} (R : ℕ) (k : Fin d) (hkR : k.val≤R) (e δ h n : ℕ) (v w : Fin d→ℝ)
    (hv : Function.Injective v) (hw : ∀ i,0<w i) (F Q : ℝ[X]) (a : ℝ) :
    (movingCutoffPolynomial_lowRank R k hkR e δ h n v w hv hw F Q).eval a =
      correctedRankCoefficient_lowRank R k hkR e δ h n v w hv hw
        (iteratedDeriv (d-1-k.val) F.eval a) (iteratedDeriv k.val Q.eval a) := by
  simp only [movingCutoffPolynomial_lowRank,cutoffInputScale_lowRank,correctedRankCoefficient_lowRank,
    eval_add,eval_mul,eval_C,Crossings.iterated_polynomial_eval]
  split_ifs <;> simp

/-- If the last true primitive equals a positive multiple of the fitted
input derivative, (M4) supplies its nonnegative multiple plus the actual
old-companion drift in one polynomial identity. -/
theorem movingCutoffPolynomial_lowRank_derivative {d : ℕ} (R : ℕ) (k : Fin d) (hkR : k.val≤R) (e δ h n : ℕ) (v w : Fin d→ℝ)
    (hv : Function.Injective v) (hw : ∀ i,0<w i) (F Q A : ℝ[X]) (s : ℝ) (hs : 0<s)
    (fit : A=C s * (derivative^[d-k.val]) F) :
    let α := cutoffInputScale_lowRank R k hkR e δ h n v w hv hw / s
    0≤α ∧ (movingCutoffPolynomial_lowRank R k hkR e δ h n v w hv hw F Q).derivative =
      C α*A+movingCutoffDrift k.val δ h n Q := by
  dsimp only
  refine ⟨div_nonneg (cutoffInputScale_lowRank_nonneg ..) hs.le,?_⟩
  rw [fit, ←mul_assoc,←C_mul, div_mul_cancel₀ _ hs.ne']
  simp only [movingCutoffPolynomial_lowRank,movingCutoffDrift,derivative_add,derivative_C_mul,
    show d-k.val=(d-1-k.val)+1 by have := k.isLt; omega,Function.iterate_succ_apply']
  split <;> simp_all


end MixedLoewner.RamifiedTrace
