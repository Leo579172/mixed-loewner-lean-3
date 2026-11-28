import MixedLoewner.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Winding of a dominant mode

This is the topological calculation for the output on `U(z) = Re(z^M)`.
It is proved directly from the continuous-angle definition of winding.
-/

noncomputable section
open Complex
open scoped ComplexConjugate
namespace MixedLoewner.Analytic

/-- The complex field consisting of a holomorphic Fourier mode and its conjugate. -/
def twoMode (C a : ℂ) (k : ℕ) (z : ℂ) : ℂ := C * (z^k + a * (conj z)^k)

private def phase (t : ℝ) : ℂ := exp ((t : ℂ) * I)

private theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  simp [phase, add_mul, Complex.exp_add]

private theorem phase_nat_mul (k : ℕ) (t : ℝ) : phase ((k : ℝ) * t) = (phase t)^k := by
  simp only [phase, ofReal_mul, ofReal_natCast, mul_assoc, Complex.exp_nat_mul]

private theorem phase_cont : Continuous phase :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

private theorem phase_ne (t : ℝ) : phase t ≠ 0 := Complex.exp_ne_zero _

private theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

private theorem phase_arg (z : ℂ) : (‖z‖ : ℂ) * phase z.arg = z :=
  Complex.norm_mul_exp_arg_mul_I z

private def remainder (a : ℂ) (k : ℕ) (t : ℝ) : ℂ :=
  1 + a * ((conj (phase t))^k / (phase t)^k)

private theorem remainder_re (a : ℂ) (ha : ‖a‖ < 1) (k : ℕ) (t : ℝ) :
    0 < (remainder a k t).re := by
  let w := a * ((conj (phase t))^k / (phase t)^k)
  have hn : ‖w‖ = ‖a‖ := by simp [w, norm_mul, norm_div, norm_pow, phase_norm]
  have hb := (abs_le.mp (Complex.abs_re_le_norm w)).1
  change 0 < 1 + w.re
  linarith

private theorem remainder_cont (a : ℂ) (k : ℕ) : Continuous (remainder a k) :=
  continuous_const.add (continuous_const.mul
    (((Complex.continuous_conj.comp phase_cont).pow k).div (phase_cont.pow k)
      (fun t => pow_ne_zero _ (phase_ne t))))

private theorem remainder_arg_cont (a : ℂ) (ha : ‖a‖ < 1) (k : ℕ) :
    Continuous (fun t => (remainder a k t).arg) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (Complex.continuousAt_arg (Or.inl (remainder_re a ha k t))).comp
    (remainder_cont a k).continuousAt

private theorem twoMode_circle (C a : ℂ) (k : ℕ) (r t : ℝ) :
    twoMode C a k (circleMap 0 r t) =
      C * (r : ℂ)^k * phase ((k : ℝ)*t) * remainder a k t := by
  rw [phase_nat_mul]
  simp only [twoMode, circleMap_zero, show exp ((t : ℂ) * I) = phase t from rfl, map_mul, Complex.conj_ofReal, mul_pow,
    remainder]
  field_simp [phase_ne]
  ring

/-- A dominant two-mode field winds exactly `k` times on every positive circle:
the factor remaining after extracting the pure phase has positive real part, so
its ordinary principal argument is a continuous periodic correction. -/
theorem twoMode_circleWinding (C a : ℂ) (hC : C ≠ 0) (ha : ‖a‖ < 1)
    (k : ℕ) (r : ℝ) (hr : 0 < r) : circleWinding (twoMode C a k) r (k : ℤ) := by
  let A := fun t : ℝ => C.arg + (k : ℝ) * t + (remainder a k t).arg
  refine ⟨A, ?_, ?_, ?_⟩
  · exact ((continuous_const.add (continuous_const.mul continuous_id)).add
      (remainder_arg_cont a ha k)).continuousOn
  · intro t _ht
    have hz : remainder a k t ≠ 0 := by
      intro hh
      have := remainder_re a ha k t
      rw [hh] at this
      exact lt_irrefl 0 this
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    rw [twoMode_circle]
    refine ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero hC (pow_ne_zero _ hrC))
      (phase_ne _)) hz, ?_⟩
    change _ = _ * phase (C.arg + (k : ℝ)*t + (remainder a k t).arg)
    rw [phase_add, phase_add]
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      phase_norm, mul_one, ofReal_mul, ofReal_pow]
    calc
      _ = ((‖C‖ : ℂ) * phase C.arg) * (r : ℂ)^k * phase ((k : ℝ)*t) *
          ((‖remainder a k t‖ : ℂ) * phase (remainder a k t).arg) := by rw [phase_arg, phase_arg]
      _ = _ := by ring
  · have hend : remainder a k (2 * Real.pi) = remainder a k 0 := by
      simp [remainder, phase, Complex.exp_two_pi_mul_I]
    dsimp only [A]
    rw [hend]
    push_cast
    ring

/-- The same winding integer works on every sufficiently small positive circle. -/
theorem twoMode_hasLocalIndex (C a : ℂ) (hC : C ≠ 0) (ha : ‖a‖ < 1) (k : ℕ) :
    HasLocalIndex (twoMode C a k) (k : ℤ) :=
  ⟨1, zero_lt_one, fun r hr _ => twoMode_circleWinding C a hC ha k r hr⟩

/-- With a positive exponent the origin is the only zero. -/
theorem twoMode_isolatedZero (C a : ℂ) (hC : C ≠ 0) (ha : ‖a‖ < 1)
    (k : ℕ) (hk : 0 < k) : IsolatedZero (twoMode C a k) := by
  refine ⟨by simp [twoMode, zero_pow hk.ne'], 1, zero_lt_one, ?_⟩
  intro z hz _ hzero
  have h := (mul_eq_zero.mp hzero).resolve_left hC
  have h' : z^k = -(a * (conj z)^k) := eq_neg_of_add_eq_zero_left h
  have hnorm := congrArg (fun w : ℂ => ‖w‖) h'
  simp only [norm_pow, norm_neg, norm_mul, norm_conj] at hnorm
  have hlt := mul_lt_mul_of_pos_right ha (pow_pos hz k)
  rw [one_mul] at hlt
  exact hlt.ne hnorm.symm

end MixedLoewner.Analytic
