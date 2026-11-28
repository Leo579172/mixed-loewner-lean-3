import MixedLoewner.AngularSubresultantBase

/-! The differential Euclidean remainder of a pair of monic coefficient rows.
Coefficient rows are padded with leading zeros when their orders differ. -/
noncomputable section
open Matrix
open scoped Topology
namespace MixedLoewner.AngularSubresultant

/-- The multiplication term in the monic first-order quotient. -/
def quotient (p q : Row) (t : ℝ) := p 1 t - prolong q 1 t

/-- Raw, unnormalized Euclidean remainder, with its two vanishing leading
coefficients removed. -/
def raw (p q : Row) (j : ℕ) (t : ℝ) :=
  p (j+2) t - prolong q (j+2) t - quotient p q t * q (j+1) t

/-- Exact coefficient identity for left division by the first-order operator. -/
theorem division (p q : Row) (hp : p 0 = 1) (hq : q 0 = 1) :
    p = prolong q + delay (scale (quotient p q) q) + delay (delay (raw p q)) := by
  funext j t
  match j with
  | 0 => simp [prolong,hp,hq,delay]
  | 1 => simp [delay,scale,quotient,hq]
  | j+2 => simp [delay,scale,raw]

/-- The two-by-two minor is one for a monic pair of consecutive orders. -/
theorem delta_one (p q : Row) (hp : p 0 = 1) (hq : q 0 = 1) (t : ℝ) :
    delta 1 p (delay q) t = 1 := by
  let A := minorMatrix 1 p (delay q) t
  change A.det = _
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv.symm]
  rw [Matrix.det_fin_two]
  change p 0 t * q 0 t - p 1 t * 0 = _
  simp [hp,hq]

/-- The four-by-four principal minor is exactly the top coefficient of the
new raw remainder, including the variable coefficient contributed by D. -/
theorem delta_two (p q : Row) (hp : p 0 = 1) (hq : q 0 = 1) (t : ℝ) :
    delta 2 p (delay q) t = raw p q 0 t := by
  let A := minorMatrix 2 p (delay q) t
  change A.det = _
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv.symm]
  rw [Matrix.det_succ_column_zero]
  apply Eq.trans (Finset.sum_eq_single (0 : Fin 4) (fun i _ hi => ?_) (by simp))
  · simp only [Fin.val_zero,pow_zero,one_mul]
    change p 0 t * Matrix.det (n := Fin 3) _ = _
    rw [Matrix.det_fin_three]
    change p 0 t * (p 0 t * (q 1 t + deriv (q 0) t) * q 1 t -
      p 0 t * (q 2 t + deriv (q 1) t) * q 0 t -
      p 1 t * (q 0 t + deriv (0 : ℝ → ℝ) t) * q 1 t +
      p 1 t * (q 2 t + deriv (q 1) t)*0 +
      p 2 t * (q 0 t + deriv (0 : ℝ → ℝ) t) * q 0 t -
      p 2 t * (q 1 t + deriv (q 0) t)*0) = _
    simp [hp,hq,raw,quotient,prolong]
    ring
  · fin_cases i <;> first | contradiction | exact mul_eq_zero_of_left (mul_zero _) _

end MixedLoewner.AngularSubresultant
