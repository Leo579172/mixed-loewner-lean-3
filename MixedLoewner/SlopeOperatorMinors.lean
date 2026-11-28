import MixedLoewner.SlopeOperator
import MixedLoewner.AngularSubresultantBase

/-! # Actual prolonged slope rows and their Taylor minor

The descending coefficient row of the slope operator acts on real
derivative data. Prolongation is ordinary real differentiation and obeys
the same rising-factorial shift as the polynomial operator. -/

noncomputable section
open Complex Polynomial Matrix Filter
open scoped Topology BigOperators Polynomial
namespace MixedLoewner.SlopeOperator

open AngularSubresultant TaylorToeplitz Characteristic

def slopeRow (n : ℕ) (Y : ℝ → ℝ) : Row :=
  fun j t => (-1:ℝ)^j*(n.ascFactorial j : ℕ)*jet Y t j

theorem polynomial_jet (Y : ℝ[X]) (j : ℕ) (t : ℝ) :
    jet Y.eval t j=(hasseDeriv j Y).eval t := by
  have hi : iteratedDeriv j Y.eval = ((derivative^[j]) Y).eval := by
    induction j with
    | zero => simp
    | succ j ih =>
      funext x
      rw [iteratedDeriv_succ,ih,Polynomial.deriv,Function.iterate_succ_apply']
  rw [jet,hi,←factorial_smul_hasseDeriv]
  simp [nsmul_eq_mul]
  field_simp

/-- On real inputs the polynomial L_A has the actual descending real row,
coefficient by coefficient, after embedding the polynomial in C. -/
theorem slopeRow_polynomial (n j : ℕ) (Y : ℝ[X]) (t : ℝ) :
    ((slopeRow n Y.eval j t : ℝ):ℂ) =
      weight n j*((hasseDeriv j Y).eval t : ℝ) := by
  simp [slopeRow,weight,polynomial_jet]

theorem jet_derivative (Y : ℝ → ℝ) (j : ℕ) (t : ℝ) :
    deriv (fun x => jet Y x j) t=(j+1:ℝ)*jet Y t (j+1) := by
  simp only [jet,iteratedDeriv_succ,deriv_div_const,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem prolong_slopeRow (n : ℕ) (Y : ℝ → ℝ) :
    prolong (slopeRow (n+1) Y)=slopeRow n Y := by
  funext j t
  cases j with
  | zero => simp [prolong,slopeRow]
  | succ j =>
    have hweight : (-1:ℝ)^(j+1)*((n+1).ascFactorial (j+1) : ℕ) +
        (j+1:ℝ)*((-1)^j*((n+1).ascFactorial j : ℕ))=(-1)^(j+1)*(n.ascFactorial (j+1):ℕ) := by
      apply Complex.ofReal_injective
      simpa [weight] using weight_derivative n j
    change _ + deriv (fun x => ((-1:ℝ)^j*((n+1).ascFactorial j : ℕ))*jet Y x j) t = _
    simp only [slopeRow,deriv_const_mul_field,jet_derivative]
    linear_combination jet Y t (j+1)*hweight

theorem prolongN_slopeRow (n u : ℕ) (hu : u ≤ n) (Y : ℝ → ℝ) :
    prolongN u (slopeRow n Y)=slopeRow (n-u) Y := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [prolongN_succ,ih (by omega),show n-u=(n-(u+1))+1 by omega,prolong_slopeRow]

/-- Ordinary differentiation of the polynomial operator itself realizes these
prolongations, for each admissible number of differentiated rows. -/
theorem iterated_derivative_LA (d n u : ℕ) (hu : u ≤ n) (A F : ℂ[X]) (ha : A.natDegree ≤ d) :
    (derivative^[u]) (LA d n A F)=LA (d+u) (n-u) A F := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Function.iterate_succ_apply',ih (by omega),show n-u=(n-(u+1))+1 by omega,
      derivative_LA _ _ _ _ (by omega)]
    congr 1

private theorem weighted_entry (n k r l : ℕ) (hk : k ≤ n) (hr : r<k) (hl : r≤l)
    (Y : ℝ → ℝ) (t : ℝ) :
    prolongN (k-1-r) (slopeRow n Y) (l-r) t =
      (-1:ℝ)^(l-r)*(n-k+l).factorial/(n-k+r).factorial*jet Y t (l-r) := by
  rw [prolongN_slopeRow n _ (by omega)]
  have hparam : n-(k-1-r)=(n-k+r)+1 := by omega
  have hs := Nat.factorial_mul_ascFactorial (n-k+r) (l-r)
  rw [show n-k+r+(l-r)=n-k+l by omega] at hs
  have hc : (((n-k+r).factorial : ℕ):ℝ)*((n-k+r+1).ascFactorial (l-r) : ℕ)=(n-k+l).factorial := by exact_mod_cast hs
  simp only [slopeRow,hparam]
  field_simp
  linear_combination (-1:ℝ)^(l-r)*jet Y t (l-r)*hc

/-- The 2k-column ordinary differential minor is exactly the signed
factorial-weighted Taylor matrix, including both zero shift blocks. -/
theorem minorMatrix_slopeRow (n k : ℕ) (hk : k ≤ n) (Y X : ℝ → ℝ) (t : ℝ) :
    minorMatrix k (slopeRow n Y) (slopeRow n X) t = scaled n k (jet Y t) (jet X t) := by
  ext i j
  cases i with
  | inl i =>
    change (if i.val ≤ (finSumFinEquiv j).val then _ else 0) =
      (if i.val ≤ (finSumFinEquiv j).val then _ * (if i.val ≤ (finSumFinEquiv j).val then _ else 0) else 0)
    split_ifs with h
    · exact weighted_entry _ _ _ _ hk i.isLt h Y t
    · rfl
  | inr i =>
    change (if i.val ≤ (finSumFinEquiv j).val then _ else 0) =
      (if i.val ≤ (finSumFinEquiv j).val then _ * (if i.val ≤ (finSumFinEquiv j).val then _ else 0) else 0)
    split_ifs with h
    · exact weighted_entry _ _ _ _ hk i.isLt h X t
    · rfl

theorem delta_slopeRow (n k : ℕ) (hk : k≤n) (Y X h : ℝ → ℝ) (t : ℝ)
    (hc : jet X t=HomogeneousBoundary.convolution (jet Y t) (jet h t)) :
    delta k (slopeRow n Y) (slopeRow n X) t =
      (-1:ℝ)^k*factorialWeight n k*(-1)^(k*(k-1)/2)*(Y t)^(k+k)*(taylorHankel h t k).det := by
  rw [delta,minorMatrix_slopeRow n k hk,scaled_det n k _ _ _ hc]
  simp only [jet,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one]
  rfl

end MixedLoewner.SlopeOperator
