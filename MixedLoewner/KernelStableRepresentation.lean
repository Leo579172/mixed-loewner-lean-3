import MixedLoewner.KernelOperatorAction
import MixedLoewner.KernelRationalIntegrals
import MixedLoewner.KernelTransformLinearity
import MixedLoewner.SlopeSymbolGeometry
import MixedLoewner.PhysicalSlopeRows

/-!
# The stable-weight transform lies in the actual homogeneous kernel

This is the inclusion part of Proposition 13.4.  The preceding finite-sum
operator action is combined with the proved half-plane contour integral.
-/
noncomputable section
open Polynomial MeasureTheory Complex
open scoped ComplexConjugate
namespace MixedLoewner.KernelMoment
open SlopeOperator

/-- The positive stable-polynomial weight used throughout Proposition 13.4. -/
def stableWeight (A : ℂ[X]) (t : ℝ) : ℝ := 1/‖A.eval (t:ℂ)‖^2

theorem stableWeight_pos (A : ℂ[X]) (hA : ∀ t : ℝ,A.eval (t:ℂ) ≠ 0) (t : ℝ) :
    0 < stableWeight A t := by
  exact one_div_pos.mpr (pow_pos (norm_pos_iff.mpr (hA t)) 2)

theorem stableWeight_continuous (A : ℂ[X]) (hA : ∀ t : ℝ,A.eval (t:ℂ) ≠ 0) :
    Continuous (stableWeight A) :=
  continuous_const.div ((A.continuous.comp Complex.continuous_ofReal).norm.pow 2)
    (fun t => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hA t)))

theorem conjugatePolynomial_eval (A : ℂ[X]) (z : ℂ) :
    (A.map (starRingEnd ℂ)).eval z = conj (A.eval (conj z)) := by
  rw [Polynomial.eval_map]
  simpa using
    (Polynomial.eval₂_at_apply (p:=A) (starRingEnd ℂ) (conj z))

/-- The norm-square factor cancels one stable symbol, leaving only its
conjugate in the denominator. -/
theorem stableWeight_cancel (A : ℂ[X]) {t : ℝ} (hA : A.eval (t:ℂ) ≠ 0) :
    A.eval (t:ℂ) * (stableWeight A t : ℂ) =
      ((A.map (starRingEnd ℂ)).eval (t:ℂ))⁻¹ := by
  rw [conjugatePolynomial_eval,Complex.conj_ofReal]
  have hc : conj (A.eval (t:ℂ)) ≠ 0 := (_root_.map_ne_zero (starRingEnd ℂ)).mpr hA
  have hn : ((‖A.eval (t:ℂ)‖^2 : ℝ):ℂ) =
      A.eval (t:ℂ)*conj (A.eval (t:ℂ)) := by
    rw [← Complex.normSq_eq_norm_sq]
    exact (Complex.mul_conj _).symm
  simp only [stableWeight,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow]
  have hn' : (‖A.eval (t:ℂ)‖:ℂ)^2 = A.eval (t:ℂ)*conj (A.eval (t:ℂ)) := by
    simpa only [Complex.ofReal_pow] using hn
  rw [hn']
  field_simp

/-- Stable symbols annihilate the convergent moment transforms of the
prescribed low degree. -/
theorem stable_transform_in_kernel (A : ℂ[X]) (m d : ℕ)
    (hdegree : A.natDegree = d)
    (hstable : ∀ z : ℂ, 0 ≤ z.im → A.eval z ≠ 0)
    (q : ℝ[X]) (hqdegree : q.natDegree+m+2 ≤ d) :
    LA d (m+1) A ((transform (stableWeight A) q (m+d)).map ofRealHom) = 0 := by
  have hreal (t : ℝ) : A.eval (t:ℂ) ≠ 0 := hstable _ (by simp)
  have hA : A ≠ 0 := by intro hz; simpa [hz] using hreal 0
  have hi : MomentsIntegrable (stableWeight A) q (m+d) :=
    KernelRational.stable_weight_moments A hreal q (m+d) (by omega)
  let p := A.map (starRingEnd ℂ)
  have hp : p ≠ 0 := (Polynomial.map_ne_zero_iff (starRingEnd ℂ).injective).mpr hA
  have hroots (z : ℂ) (hz : z ∈ p.roots) : 0 < z.im := by
    have hzero := (Polynomial.mem_roots hp).mp hz
    change (A.map (starRingEnd ℂ)).eval z = 0 at hzero
    rw [conjugatePolynomial_eval] at hzero
    by_contra hnonpos
    have him : 0 ≤ (conj z).im := by simp only [Complex.conj_im]; linarith
    exact ((_root_.map_ne_zero (starRingEnd ℂ)).mpr (hstable (conj z) him)) hzero
  apply Polynomial.funext
  intro x
  rw [LA_transform_eval (stableWeight A) q m d hi A hdegree.le x,eval_zero]
  let r : ℂ[X] := q.map ofRealHom*(C x-X)^m
  have hrd : r.natDegree+2 ≤ p.natDegree := by
    have hd1 : (C x-X : ℂ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hd2 := Polynomial.natDegree_mul_le (p:=q.map ofRealHom) (q:=(C x-X)^m)
    simp only [Polynomial.natDegree_map,Polynomial.natDegree_pow] at hd2
    have hdm : m*(C x-X : ℂ[X]).natDegree ≤ m := by
      simpa only [mul_one] using Nat.mul_le_mul_left m hd1
    change r.natDegree+2 ≤ (A.map (starRingEnd ℂ)).natDegree
    rw [natDegree_map,hdegree]
    dsimp only [r]
    omega
  have hint := (KernelRational.upper_poles_integral_eq_zero p r hp hroots hrd).2
  have he (t : ℝ) : A.eval (t:ℂ)*(x-(t:ℂ))^m*(q.eval t*stableWeight A t : ℝ) =
      r.eval (t:ℂ)/p.eval (t:ℂ) := by
    have hqeval : (q.map ofRealHom).eval (t:ℂ) = (q.eval t : ℝ) := by
      rw [eval_map]
      exact Polynomial.eval₂_at_apply ofRealHom t
    dsimp only [r,p]
    rw [eval_mul,eval_pow,eval_sub,eval_C,eval_X,hqeval]
    push_cast
    calc
      _ = (x-(t:ℂ))^m*(q.eval t : ℝ)*(A.eval (t:ℂ)*(stableWeight A t:ℂ)) := by ring
      _ = _ := by rw [stableWeight_cancel A (hreal t),div_eq_mul_inv]; ring
  have hzero : (∫t:ℝ,A.eval (t:ℂ)*(x-(t:ℂ))^m*(q.eval t*stableWeight A t : ℝ)) = 0 := by
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall he),hint]
  rw [hzero,mul_zero]

/-- Admissibility prevents cancellation of the top symbol coefficient. -/
theorem physical_symbol_natDegree (bs : List ℂ) (hb : ∀ b ∈ bs, ‖b‖ < 1) :
    (slopeSymbol bs).natDegree = bs.length := by
  induction bs with
  | nil => simp [slopeSymbol]
  | cons b bs ih =>
    have hb0 := hb b (by simp)
    have htail : ∀ a ∈ bs, ‖a‖ < 1 := fun a ha => hb a (by simp [ha])
    have hax : ax b ≠ 0 := by
      apply div_ne_zero _ (by norm_num)
      intro he
      have H : b = -1 := by linear_combination he
      simp [H] at hb0
    have htail0 : slopeSymbol bs ≠ 0 := by
      intro hz
      have he := slopeSymbol_ne_upper bs htail 0 (by simp)
      simp [hz] at he
    rw [slopeSymbol,affine_slope_factor hb0,mul_assoc,
      natDegree_C_mul (neg_ne_zero.mpr hax),
      natDegree_mul (X_add_C_ne_zero _) htail0,natDegree_X_add_C,ih htail]
    simp [Nat.add_comm]

/-- The physical mixed symbol annihilates all stable-weight transforms in
the dimension prescribed by Proposition 13.4. -/
theorem physical_transform_in_kernel (bs : List ℂ) (hb : ∀ b ∈ bs, ‖b‖ < 1)
    (m : ℕ) (q : ℝ[X]) (hdegree : q.natDegree+m+2 ≤ bs.length) :
    LA bs.length (m+1) (slopeSymbol bs)
      ((transform (stableWeight (slopeSymbol bs)) q (m+bs.length)).map ofRealHom) = 0 :=
  stable_transform_in_kernel (slopeSymbol bs) m bs.length (physical_symbol_natDegree bs hb)
    (slopeSymbol_ne_upper bs hb) q hdegree

end MixedLoewner.KernelMoment
