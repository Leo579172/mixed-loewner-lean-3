import MixedLoewner.AngularHankel
import MixedLoewner.HomogeneousBoundary
import MixedLoewner.AnalyticTraceUniqueness
import Mathlib.LinearAlgebra.Matrix.Block

/-! # The shifted Taylor determinant in the angular division chain

Rows of shifts of the pair `(Y,X)` are reduced by truncated multiplication
with the Toeplitz matrix of `Y`. After division only the reversed Taylor
Hankel matrix of `h=X/Y` contributes to the determinant. -/
noncomputable section
open Matrix Finset
open scoped BigOperators
namespace MixedLoewner.TaylorToeplitz

def entry (y : ℕ → ℝ) (i j : ℕ) : ℝ := if i ≤ j then y (j-i) else 0

def toeplitz (N : ℕ) (y : ℕ → ℝ) : Matrix (Fin N) (Fin N) ℝ := fun i j => entry y i.val j.val

def hankel (k : ℕ) (h : ℕ → ℝ) : Matrix (Fin k) (Fin k) ℝ := fun i j => h (i.val+j.val+1)

private theorem toeplitz_det (N : ℕ) (y : ℕ → ℝ) : (toeplitz N y).det = y 0 ^ N := by
  have ht : (toeplitz N y).BlockTriangular id := fun i j h => if_neg (not_le.mpr h)
  rw [Matrix.det_of_upperTriangular ht]
  simp [toeplitz,entry]

private theorem toeplitz_mul (N : ℕ) (h y : ℕ → ℝ) :
    toeplitz N h * toeplitz N y = toeplitz N (HomogeneousBoundary.convolution y h) := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ a : Fin N, entry h i.val a.val * entry y a.val j.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun a => entry h i.val a * entry y a j.val) N]
  by_cases hij : i.val ≤ j.val
  · have subset : Ico i.val (j.val+1) ⊆ range N := by intro v hv; simpa using (mem_Ico.mp hv).2.trans_le j.isLt
    have red := Finset.sum_subset (f := fun a => entry h i.val a * entry y a j.val) subset (by
      intro a _ ha
      by_cases h1 : i.val ≤ a
      · have h2 : ¬ a ≤ j.val := fun h2 => ha (mem_Ico.mpr ⟨h1,by omega⟩)
        simp [entry,h2]
      · simp [entry,h1])
    rw [←red,sum_Ico_eq_sum_range]
    unfold toeplitz entry HomogeneousBoundary.convolution
    simp only [if_pos hij]
    rw [show j.val+1-i.val = (j.val-i.val)+1 by omega]
    apply Finset.sum_congr rfl
    intro v hv
    have hv' := mem_range.mp hv
    have hle : i.val+v ≤ j.val := by omega
    simp [entry,hle,show j.val-(i.val+v) = j.val-i.val-v by omega,mul_comm]
  · change _ = entry _ i.val j.val
    rw [entry,if_neg hij]
    apply Finset.sum_eq_zero
    intro a _
    by_cases h1 : i.val ≤ a
    · simp [entry,show ¬ a ≤ j.val by omega]
    · simp [entry,h1]

/-- The shifts `v^rY` and `v^rX` in that block order, through degree `2k-1`. -/
def shifted (k : ℕ) (Y X : ℕ → ℝ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  fun r j => Sum.elim (fun i => entry Y i.val (finSumFinEquiv j).val)
    (fun i => entry X i.val (finSumFinEquiv j).val) r

private def cutRows (k : ℕ) (A B : Matrix (Fin (k+k)) (Fin (k+k)) ℝ) :
    Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ := fun r j =>
  Sum.elim (fun i : Fin k => A (i.castAdd k) (finSumFinEquiv j))
    (fun i : Fin k => B (i.castAdd k) (finSumFinEquiv j)) r

private theorem cutRows_mul (k : ℕ) (A B T : Matrix (Fin (k+k)) (Fin (k+k)) ℝ) :
    cutRows k (A*T) (B*T) = cutRows k A B * T.submatrix finSumFinEquiv finSumFinEquiv := by
  ext i j
  cases i with
  | inl i =>
    exact (finSumFinEquiv.sum_comp (fun v => A (i.castAdd k) v * T v (finSumFinEquiv j))).symm
  | inr i =>
    exact (finSumFinEquiv.sum_comp (fun v => B (i.castAdd k) v * T v (finSumFinEquiv j))).symm

private theorem reduced (k : ℕ) (h : ℕ → ℝ) :
    cutRows k 1 (toeplitz (k+k) h) = Matrix.fromBlocks 1 0 (toeplitz k h)
      ((hankel k h).submatrix Fin.revPerm id) := by
  ext i j
  cases i with
  | inl i => cases j with
    | inl j => simp [cutRows,Matrix.one_apply]
    | inr j => simp [cutRows,Matrix.one_apply]; intro he; have := congrArg Fin.val he; simp at this; omega
  | inr i => cases j with
    | inl j => rfl
    | inr j =>
      change entry h i.val (k+j.val) = h (i.rev.val+j.val+1)
      rw [entry, if_pos (by omega)]
      congr 1
      simp [Fin.val_rev]; omega

/-- The central determinant identity before evaluating the reversal permutation's
sign. It also holds when the leading coefficient of Y vanishes. -/
theorem shifted_det (k : ℕ) (Y X h : ℕ → ℝ) (hc : X = HomogeneousBoundary.convolution Y h) :
    (shifted k Y X).det = (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) : ℤˣ) *
      (hankel k h).det * Y 0 ^ (k+k) := by
  subst X
  let T := toeplitz (k+k) Y
  have hm : shifted k Y (HomogeneousBoundary.convolution Y h) =
      cutRows k (1*T) (toeplitz (k+k) h * T) := by rw [one_mul,toeplitz_mul]; rfl
  rw [hm,cutRows_mul,Matrix.det_mul,reduced,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul,
    Matrix.det_permute,Matrix.det_submatrix_equiv_self,toeplitz_det]

open Filter Polynomial RamifiedTrace Characteristic
open scoped Topology

def jet (f : ℝ → ℝ) (t : ℝ) (n : ℕ) := iteratedDeriv n f t / n.factorial

private theorem represents_jet {f : ℝ → ℝ} {t : ℝ} (hf : AnalyticAt ℝ f t) :
    RamifiedTrace.Represents (fun x => f (t+x)) (jet f t) := by
  unfold RamifiedTrace.Represents
  simpa only [hasFPowerSeriesAt_iff,zero_add,jet] using hf.hasFPowerSeriesAt

/-- The convolution used in the determinant identity holds for the ordinary
Taylor jets of an actual analytic quotient, at any point of its chart. -/
theorem jet_convolution {X Y h : ℝ → ℝ} {t : ℝ} (hX : AnalyticAt ℝ X t)
    (hY : AnalyticAt ℝ Y t) (hh : AnalyticAt ℝ h t) (he : X =ᶠ[𝓝 t] fun x => Y x*h x) :
    jet X t = HomogeneousBoundary.convolution (jet Y t) (jet h t) := by
  apply (represents_jet hX).uniqueCoefficients ((represents_jet hh).cauchy (represents_jet hY))
  have ht : Tendsto (fun x : ℝ => t+x) (𝓝 0) (𝓝 t) := by
    simpa using ((continuous_const.add continuous_id).continuousAt (x := (0:ℝ)) :
       ContinuousAt (fun x : ℝ => t+x) 0).tendsto
  exact ht.eventually he

private theorem eval_analytic (p : Polynomial ℝ) (t : ℝ) : AnalyticAt ℝ p.eval t := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.fun_add hq
  | monomial n a => simpa only [eval_monomial] using
      (analyticAt_const (𝕜 := ℝ) (v := a) (x := t)).fun_mul (analyticAt_id.pow n)

/-- For the stable pair in the real phase chart, every shifted minor through
order d is nonzero. This conclusion uses actual symbol polynomials and the
strict positive-definite Taylor Hankel calculation. -/
theorem shifted_symbol_nonzero {d : ℕ} {α : Fin d → ℂ} (data : CharacteristicData α)
    (k : ℕ) (hk : k ≤ d) (t : ℝ) (ht : ∀ i, t ≠ data.c i) :
    (shifted k (jet (symbolParts (List.ofFn α)).1.eval t)
      (jet (fun x => -((symbolParts (List.ofFn α)).2.eval x)) t)).det ≠ 0 := by
  let Y := (symbolParts (List.ofFn α)).1.eval
  let X (x : ℝ) := -((symbolParts (List.ofFn α)).2.eval x)
  let h (x : ℝ) := X x / Y x
  have hY : AnalyticAt ℝ Y t := eval_analytic _ _
  have hX : AnalyticAt ℝ X t := (eval_analytic _ _).neg
  have hy : Y t ≠ 0 := by
    dsimp [Y]; rw [data.real_eq]; exact Lagrange.eval_nodal_not_at_node (fun i _ => ht i)
  have hq : AnalyticAt ℝ h t := hX.div hY hy
  have he : X =ᶠ[𝓝 t] fun x => Y x*h x := by
    filter_upwards [hY.continuousAt.eventually_ne hy] with x hx
    dsimp [h]; field_simp
  have hd := data.ratio_hankel_det_pos k hk t ht
  have hh : (hankel k (jet h t)).det ≠ 0 := (show 0 < (hankel k (jet h t)).det from hd).ne'
  have hz : jet Y t 0 ≠ 0 := by simpa [jet] using hy
  change (shifted k (jet Y t) (jet X t)).det ≠ 0
  rw [shifted_det k _ _ _ (jet_convolution hX hY hq he)]
  have hs : (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) : ℤˣ) : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k))).ne_zero
  exact mul_ne_zero (mul_ne_zero hs hh) (pow_ne_zero _ hz)

end MixedLoewner.TaylorToeplitz
