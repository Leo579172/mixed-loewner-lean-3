import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Tactic

/-! # Homogeneous binary forms in projective complex coordinates

An arbitrary homogeneous binary form with complex coefficients is written
in the real coordinates x=Re z and y=Im z. The explicit change of variables
below rewrites it as conj(z)^e * q(z / conj(z)) for a polynomial of degree at
most e. The identity also holds at the origin, including for e=0.
-/
noncomputable section
open Complex Polynomial
open scoped BigOperators ComplexConjugate
namespace MixedLoewner.Analytic

/-- The coefficient of x^i y^(e-i) is c i. -/
def realCoordinateForm (e : ℕ) (c : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (e+1), c i * (z.re : ℂ)^i * (z.im : ℂ)^(e-i)

def xPolynomial : Polynomial ℂ := C (1/2) * (X+1)
def yPolynomial : Polynomial ℂ := C (1/(2*I)) * (X-1)

/-- The dehomogenization in the projective parameter t=z/conj(z). -/
def coordinatePolynomial (e : ℕ) (c : ℕ → ℂ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (e+1), C (c i) * (xPolynomial^i * yPolynomial^(e-i))

theorem coordinatePolynomial_degree (e : ℕ) (c : ℕ → ℂ) :
    (coordinatePolynomial e c).natDegree ≤ e := by
  have hx : xPolynomial.natDegree ≤ 1 := by
    apply (natDegree_C_mul_le _ _).trans
    exact (natDegree_add_le _ _).trans (by simp)
  have hy : yPolynomial.natDegree ≤ 1 := by
    apply (natDegree_C_mul_le _ _).trans
    exact (natDegree_sub_le _ _).trans (by simp)
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hi' : i ≤ e := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
  apply (natDegree_C_mul_le _ _).trans
  calc
    _ ≤ i * 1 + (e-i) * 1 := natDegree_mul_le_of_le
      (natDegree_pow_le_of_le _ hx) (natDegree_pow_le_of_le _ hy)
    _ = e := by omega

private theorem coordinate_eval (z : ℂ) :
    conj z * xPolynomial.eval (z / conj z) = z.re ∧
    conj z * yPolynomial.eval (z / conj z) = z.im := by
  by_cases hz : z = 0
  · subst z
    simp
  have hc : conj z ≠ 0 := by simpa using hz
  simp only [xPolynomial, yPolynomial, eval_mul, eval_add, eval_sub, eval_X, eval_one, eval_C]
  rw [Complex.re_eq_add_conj, Complex.im_eq_sub_conj]
  constructor <;> field_simp <;> ring

theorem realCoordinateForm_eq_projective (e : ℕ) (c : ℕ → ℂ) (z : ℂ) :
    realCoordinateForm e c z =
      (conj z)^e * (coordinatePolynomial e c).eval (z / conj z) := by
  simp only [realCoordinateForm,coordinatePolynomial,eval_finset_sum,eval_mul,eval_pow,eval_C,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ e := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
  obtain ⟨hx,hy⟩ := coordinate_eval z
  rw [← hx, ← hy, mul_pow, mul_pow]
  calc
    _ = ((conj z)^i * (conj z)^(e-i)) *
      (c i * (xPolynomial.eval (z/conj z)^i * yPolynomial.eval (z/conj z)^(e-i))) := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hi']

/-- Every unit projective parameter is z/conj(z) in a nonzero real direction. -/
theorem exists_conj_ratio_of_norm_one {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ z : ℂ, z ≠ 0 ∧ z / conj z = w := by
  by_cases hw' : w = -1
  · subst w
    refine ⟨I, Complex.I_ne_zero, ?_⟩
    simp
  have hz : w+1 ≠ 0 := by
    intro hh
    apply hw'
    linear_combination hh
  have hc : conj (w+1) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz
  refine ⟨w+1,hz,(div_eq_iff hc).mpr ?_⟩
  have hnorm : w * conj w = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hw]
    norm_num
  rw [map_add, map_one, mul_add, hnorm, mul_one, add_comm]

/-- Nonvanishing in every real direction transfers to the unit projective circle. -/
theorem coordinatePolynomial_regular {e : ℕ} {c : ℕ → ℂ}
    (hr : ∀ z : ℂ, z ≠ 0 → realCoordinateForm e c z ≠ 0) :
    ∀ w : ℂ, ‖w‖ = 1 → (coordinatePolynomial e c).eval w ≠ 0 := by
  intro w hw hw0
  obtain ⟨z,hz,rfl⟩ := exists_conj_ratio_of_norm_one hw
  apply hr z hz
  rw [realCoordinateForm_eq_projective,hw0,mul_zero]

/-- Sum of evaluations on all words with i real basis vectors and e-i imaginary ones. -/
def diagonalCoefficients {e : ℕ} (A : ContinuousMultilinearMap ℝ (fun _ : Fin e => ℂ) ℂ)
    (i : ℕ) : ℂ :=
  ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin e) => s.card = i),
    A (s.piecewise (fun _ => 1) (fun _ => I))

/-- A real multilinear Taylor coefficient evaluated on the diagonal is a homogeneous
coordinate polynomial. Symmetry of the multilinear map is unnecessary. -/
theorem diagonal_eq_realCoordinateForm {e : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin e => ℂ) ℂ) (z : ℂ) :
    A (fun _ => z) = realCoordinateForm e (diagonalCoefficients A) z := by
  classical
  let basisTerm (s : Finset (Fin e)) : ℂ := A (s.piecewise (fun _ => 1) (fun _ => I))
  have ht (s : Finset (Fin e)) :
      A (s.piecewise (fun _ => z.re • (1:ℂ)) (fun _ => z.im • I)) =
        basisTerm s * (z.re : ℂ)^s.card * (z.im : ℂ)^(e-s.card) := by
    let scale := s.piecewise (fun _ => z.re) (fun _ => z.im)
    have heq : s.piecewise (fun _ => z.re • (1:ℂ)) (fun _ => z.im • I) =
        fun i => scale i • s.piecewise (fun _ => (1:ℂ)) (fun _ => I) i := by
      funext i
      by_cases hi : i ∈ s <;> simp [scale,Finset.piecewise,hi]
    have hscale : (∏ i, scale i) = z.re^s.card * z.im^(e-s.card) := by
      dsimp [scale]
      rw [Finset.prod_piecewise]
      simp [← Finset.compl_eq_univ_sdiff, Finset.card_compl]
    rw [heq, A.map_smul_univ, hscale, Complex.real_smul]
    push_cast
    dsimp [basisTerm]
    ring
  have hslots : (fun _ : Fin e => z) =
      (fun _ => z.re • (1:ℂ)) + (fun _ => z.im • I) := by
    funext i
    simp [Complex.real_smul,Complex.re_add_im]
  rw [hslots,A.map_add_univ]
  simp_rw [ht]
  have hcard (s : Finset (Fin e)) (_ : s ∈ (Finset.univ : Finset (Finset (Fin e)))) :
      s.card ∈ Finset.range (e+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using s.card_le_univ))
  rw [← Finset.sum_fiberwise_of_maps_to hcard]
  unfold realCoordinateForm
  apply Finset.sum_congr rfl
  intro i _
  simp only [diagonalCoefficients,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [(Finset.mem_filter.mp hs).2]

open scoped Topology
open Asymptotics

/-- At the first nonvanishing homogeneous order, the power-series remainder is little-o
of that order, even if the chosen formal multilinear series is nonsymmetric. -/
theorem realCoordinateForm_remainder {g : ℂ → ℂ} {p : FormalMultilinearSeries ℝ ℂ ℂ}
    (hp : HasFPowerSeriesAt g p 0) {e : ℕ}
    (hlower : ∀ i < e, ∀ z : ℂ, p i (fun _ => z) = 0) :
    (fun z => g z - realCoordinateForm e (diagonalCoefficients (p e)) z)
      =o[𝓝 0] (fun z : ℂ => z^e) := by
  have heq (z : ℂ) : p.partialSum (e+1) z = realCoordinateForm e (diagonalCoefficients (p e)) z := by
    rw [FormalMultilinearSeries.partialSum,Finset.sum_range_succ]
    rw [Finset.sum_eq_zero (fun i hi => hlower i (Finset.mem_range.mp hi) z),zero_add]
    exact diagonal_eq_realCoordinateForm _ _
  have hbig := hp.isBigO_sub_partialSum_pow (e+1)
  simp only [zero_add,heq] at hbig
  apply IsLittleO.of_norm_right
  simpa only [norm_pow] using hbig.trans_isLittleO (isLittleO_norm_pow_norm_pow (Nat.lt_succ_self e))

end MixedLoewner.Analytic
