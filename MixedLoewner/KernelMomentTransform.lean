import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# The polynomial integral transform used in the homogeneous kernel

This file formalizes the moment expansion and injectivity argument in
Proposition 13.4 of the updated paper.  Its weight is an arbitrary positive
continuous function; the stable-polynomial weight is a later specialization.
It also proves the positive even-power case of Lemma 6.2 directly.

No assertion here assumes a root-counting bound or an injectivity certificate.
The hypotheses on moments are ordinary Bochner integrability hypotheses.
-/

noncomputable section
open MeasureTheory Polynomial Finset
open scoped BigOperators

namespace MixedLoewner.KernelMoment

/-- The moments of the signed density `q(t) w(t)`. -/
def moment (w : ℝ → ℝ) (q : ℝ[X]) (j : ℕ) : ℝ :=
  ∫ t : ℝ, t ^ j * q.eval t * w t

/-- All moments needed to expand a transform of degree `n` converge. -/
def MomentsIntegrable (w : ℝ → ℝ) (q : ℝ[X]) (n : ℕ) : Prop :=
  ∀ j ≤ n, Integrable (fun t : ℝ => t ^ j * q.eval t * w t)

/-- Coefficientwise version of `∫ (x-t)^n q(t)w(t) dt`. -/
def transform (w : ℝ → ℝ) (q : ℝ[X]) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n + 1), monomial k
    ((-1 : ℝ) ^ (k + n) * (n.choose k : ℝ) * moment w q (n - k))

theorem transform_coeff (w : ℝ → ℝ) (q : ℝ[X]) {n k : ℕ} (hk : k ≤ n) :
    (transform w q n).coeff k =
      (-1 : ℝ) ^ (k + n) * (n.choose k : ℝ) * moment w q (n - k) := by
  simp [transform, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial,
    mem_range.mpr (Nat.lt_succ_of_le hk)]

theorem transform_natDegree_le (w : ℝ → ℝ) (q : ℝ[X]) (n : ℕ) :
    (transform w q n).natDegree ≤ n := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  exact (Polynomial.natDegree_monomial_le _).trans
    (Nat.le_of_lt_succ (mem_range.mp hk))

theorem transform_eq_zero_iff (w : ℝ → ℝ) (q : ℝ[X]) (n : ℕ) :
    transform w q n = 0 ↔ ∀ j ≤ n, moment w q j = 0 := by
  constructor
  · intro h j hj
    have hc := congrArg (fun p : ℝ[X] => p.coeff (n - j)) h
    dsimp only at hc
    rw [transform_coeff w q (n := n) (k := n - j) (Nat.sub_le _ _), Polynomial.coeff_zero,
      Nat.sub_sub_self hj] at hc
    have hn : (n.choose (n - j) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (Nat.sub_le _ _)))
    exact (mul_eq_zero.mp hc).resolve_left (mul_ne_zero (pow_ne_zero _ (by norm_num)) hn)
  · intro h
    simp [transform, h _ (Nat.sub_le n _)]

/-- The coefficientwise transform is the integral appearing in the paper. -/
theorem transform_eval (w : ℝ → ℝ) (q : ℝ[X]) (n : ℕ)
    (hi : MomentsIntegrable w q n) (x : ℝ) :
    (transform w q n).eval x = ∫ t : ℝ, (x - t) ^ n * q.eval t * w t := by
  have he (t : ℝ) :
      (x - t) ^ n * q.eval t * w t =
        ∑ k ∈ range (n + 1),
          ((-1 : ℝ) ^ (k + n) * x ^ k * (n.choose k : ℝ)) *
            (t ^ (n - k) * q.eval t * w t) := by
    rw [sub_pow, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [show (fun t : ℝ => (x - t) ^ n * q.eval t * w t) = _ from funext he,
    integral_finset_sum _ (fun k hk =>
      (hi (n-k) (Nat.sub_le _ _)).const_mul _)]
  simp only [transform, eval_finset_sum, eval_monomial, moment, integral_const_mul]
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- Vanishing moments force the square integral to vanish. -/
theorem square_integral_eq_zero (w : ℝ → ℝ) (q : ℝ[X]) {n : ℕ}
    (hq : q.natDegree ≤ n) (hi : MomentsIntegrable w q n)
    (hz : ∀ j ≤ n, moment w q j = 0) :
    ∫ t : ℝ, (q.eval t) ^ 2 * w t = 0 := by
  have he (t : ℝ) : (q.eval t) ^ 2 * w t =
      ∑ j ∈ range (n + 1), q.coeff j * (t ^ j * q.eval t * w t) := by
    calc
      (q.eval t) ^ 2 * w t = q.eval t * (q.eval t * w t) := by ring
      _ = (∑ j ∈ range (n+1), q.coeff j * t^j) * (q.eval t * w t) := by
        rw [← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq)]
      _ = _ := by rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring
  rw [show (fun t : ℝ => (q.eval t)^2 * w t) = _ from funext he,
    integral_finset_sum _ (fun j hj =>
      (hi j (Nat.le_of_lt_succ (mem_range.mp hj))).const_mul _)]
  apply Finset.sum_eq_zero
  intro j hj
  rw [integral_const_mul, show (∫ t : ℝ, t^j*q.eval t*w t) = 0 from
    hz j (Nat.le_of_lt_succ (mem_range.mp hj)), mul_zero]

/-- The same finite expansion proves the square integrable. -/
theorem square_integrable (w : ℝ → ℝ) (q : ℝ[X]) {n : ℕ}
    (hq : q.natDegree ≤ n) (hi : MomentsIntegrable w q n) :
    Integrable (fun t : ℝ => (q.eval t) ^ 2 * w t) := by
  have he : (fun t : ℝ => (q.eval t)^2*w t) =
      fun t => ∑ j ∈ range (n+1), q.coeff j * (t^j*q.eval t*w t) := by
    funext t
    calc
      (q.eval t)^2*w t = q.eval t*(q.eval t*w t) := by ring
      _ = (∑ j ∈ range (n+1),q.coeff j*t^j)*(q.eval t*w t) := by
        rw [← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq)]
      _ = _ := by rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring
  rw [he]
  exact integrable_finset_sum _ (fun j hj =>
    (hi j (Nat.le_of_lt_succ (mem_range.mp hj))).const_mul _)

/-- Positivity gives the injectivity step of Proposition 13.4. -/
theorem eq_zero_of_moments_eq_zero (w : ℝ → ℝ) (hw : Continuous w)
    (hwpos : ∀ t, 0 < w t) (q : ℝ[X]) {n : ℕ}
    (hq : q.natDegree ≤ n) (hi : MomentsIntegrable w q n)
    (hz : ∀ j ≤ n, moment w q j = 0) : q = 0 := by
  by_contra hq0
  have hx : ∃ x : ℝ, q.eval x ≠ 0 := by
    by_contra h
    push_neg at h
    apply hq0
    apply Polynomial.funext
    simpa using h
  obtain ⟨x,hx⟩ := hx
  have hpos : 0 < ∫ t : ℝ, (q.eval t)^2*w t :=
    integral_pos_of_integrable_nonneg_nonzero
      ((q.continuous.pow 2).mul hw) (square_integrable w q hq hi)
      (fun t => mul_nonneg (sq_nonneg _) (hwpos t).le)
      (mul_ne_zero (pow_ne_zero _ hx) (ne_of_gt (hwpos x)))
  rw [square_integral_eq_zero w q hq hi hz] at hpos
  exact (lt_irrefl _ hpos)

theorem transform_ne_zero (w : ℝ → ℝ) (hw : Continuous w)
    (hwpos : ∀ t, 0 < w t) (q : ℝ[X]) {n : ℕ}
    (hq : q.natDegree ≤ n) (hi : MomentsIntegrable w q n) (hq0 : q ≠ 0) :
    transform w q n ≠ 0 := by
  intro h
  exact hq0 (eq_zero_of_moments_eq_zero w hw hwpos q hq hi
    ((transform_eq_zero_iff w q n).mp h))


/-- The finite binomial expansion also gives integrability of the transform integrand. -/
theorem transform_integrable (w : ℝ → ℝ) (q : ℝ[X]) (n : ℕ)
    (hi : MomentsIntegrable w q n) (x : ℝ) :
    Integrable (fun t : ℝ => (x-t)^n*q.eval t*w t) := by
  have he : (fun t : ℝ => (x-t)^n*q.eval t*w t) =
      fun t => ∑ k ∈ range (n+1),
        ((-1 : ℝ)^(k+n)*x^k*(n.choose k : ℝ))*(t^(n-k)*q.eval t*w t) := by
    funext t
    rw [sub_pow, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [he]
  exact integrable_finset_sum _ (fun k hk => (hi (n-k) (Nat.sub_le _ _)).const_mul _)

theorem MomentsIntegrable.sub {w : ℝ → ℝ} {p q : ℝ[X]} {n : ℕ}
    (hp : MomentsIntegrable w p n) (hq : MomentsIntegrable w q n) :
    MomentsIntegrable w (p-q) n := by
  intro j hj
  simpa only [eval_sub, mul_sub, sub_mul] using (hp j hj).sub (hq j hj)

theorem moment_sub (w : ℝ → ℝ) (p q : ℝ[X]) {n j : ℕ} (hj : j ≤ n)
    (hp : MomentsIntegrable w p n) (hq : MomentsIntegrable w q n) :
    moment w (p-q) j = moment w p j - moment w q j := by
  simp only [moment, eval_sub, mul_sub, sub_mul]
  exact integral_sub (hp j hj) (hq j hj)

/-- Injectivity of the integral representation, before the stable-weight specialization. -/
theorem transform_injective (w : ℝ → ℝ) (hw : Continuous w)
    (hwpos : ∀ t, 0 < w t) (p q : ℝ[X]) {n : ℕ}
    (hpdeg : p.natDegree ≤ n) (hqdeg : q.natDegree ≤ n)
    (hp : MomentsIntegrable w p n) (hq : MomentsIntegrable w q n)
    (he : transform w p n = transform w q n) : p = q := by
  apply sub_eq_zero.mp
  apply eq_zero_of_moments_eq_zero w hw hwpos (p-q)
    ((Polynomial.natDegree_sub_le p q).trans (max_le hpdeg hqdeg)) (hp.sub hq)
  intro j hj
  rw [moment_sub w p q hj hp hq]
  apply sub_eq_zero.mpr
  have hc := congrArg (fun r : ℝ[X] => r.coeff (n-j)) he
  dsimp only at hc
  rw [transform_coeff w p (n := n) (k := n-j) (Nat.sub_le _ _),
    transform_coeff w q (n := n) (k := n-j) (Nat.sub_le _ _),
    Nat.sub_sub_self hj] at hc
  have hn : (n.choose (n-j) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (Nat.sub_le _ _)))
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (by norm_num)) hn) hc

/-- The even-degree base case of Lemma 6.2: a nonnegative density gives a
strictly positive transform at every real point. -/
theorem transform_pos_of_even (w : ℝ → ℝ) (hw : Continuous w)
    (hwpos : ∀ t, 0 < w t) (q : ℝ[X]) {n : ℕ}
    (hn : Even n) (hi : MomentsIntegrable w q n)
    (hq0 : q ≠ 0) (hqpos : ∀ t, 0 ≤ q.eval t) (x : ℝ) :
    0 < (transform w q n).eval x := by
  have hx : ∃ t : ℝ, ((X-C x)*q).eval t ≠ 0 := by
    by_contra h
    push_neg at h
    have hz : (X-C x)*q = 0 := by
      apply Polynomial.funext
      simpa using h
    exact (mul_ne_zero (X_sub_C_ne_zero x) hq0) hz
  obtain ⟨t,ht⟩ := hx
  simp only [eval_mul,eval_sub,eval_X,eval_C,ne_eq,mul_eq_zero,not_or] at ht
  rw [transform_eval w q n hi x]
  apply integral_pos_of_integrable_nonneg_nonzero
    ((((continuous_const.sub continuous_id).pow n).mul q.continuous).mul hw)
    (transform_integrable w q n hi x)
    (fun t => mul_nonneg (mul_nonneg (hn.pow_nonneg _) (hqpos t)) (hwpos t).le)
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr
    (sub_ne_zero.mp ht.1).symm)) ht.2) (ne_of_gt (hwpos t))

/-- In particular the even transform has no real roots, counted or otherwise. -/
theorem transform_roots_eq_zero_of_even (w : ℝ → ℝ) (hw : Continuous w)
    (hwpos : ∀ t, 0 < w t) (q : ℝ[X]) {n : ℕ}
    (hn : Even n) (hi : MomentsIntegrable w q n)
    (hq0 : q ≠ 0) (hqpos : ∀ t, 0 ≤ q.eval t) :
    (transform w q n).roots = 0 := by
  apply Multiset.eq_zero_iff_forall_not_mem.mpr
  intro x hx
  have hx0 : (transform w q n).eval x = 0 := (Polynomial.mem_roots'.mp hx).2
  exact (ne_of_gt (transform_pos_of_even w hw hwpos q hn hi hq0 hqpos x)) hx0


/-- Differentiation of the finite moment polynomial lowers the power by one.
No differentiation-under-the-integral theorem is required. -/
theorem transform_derivative (w : ℝ → ℝ) (q : ℝ[X]) (n : ℕ) :
    (transform w q (n+1)).derivative = C (n+1 : ℝ) * transform w q n := by
  ext k
  rw [Polynomial.coeff_derivative, Polynomial.coeff_C_mul]
  by_cases hk : k ≤ n
  · rw [transform_coeff w q (Nat.add_le_add_right hk 1), transform_coeff w q hk]
    have hchoose : (n+1 : ℝ) * (n.choose k : ℝ) =
        ((n+1).choose (k+1) : ℝ) * (k+1 : ℝ) := by
      exact_mod_cast Nat.succ_mul_choose_eq n k
    rw [show k+1+(n+1) = (k+n)+2 by omega, pow_add]
    simp only [Nat.add_sub_add_right, neg_one_sq, mul_one]
    calc
      _ = ((n+1).choose (k+1) : ℝ) * (k+1 : ℝ) *
          ((-1 : ℝ)^(k+n)*moment w q (n-k)) := by ring
      _ = (n+1 : ℝ) * (n.choose k : ℝ) *
          ((-1 : ℝ)^(k+n)*moment w q (n-k)) := by rw [← hchoose]
      _ = _ := by ring
  · have hkn : n < k := Nat.lt_of_not_ge hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      ((transform_natDegree_le w q (n+1)).trans_lt (Nat.add_lt_add_right hkn 1)),
      Polynomial.coeff_eq_zero_of_natDegree_lt
      ((transform_natDegree_le w q n).trans_lt hkn)]
    ring

/-- For an odd power the derivative is strictly positive for a nonnegative,
nonzero density. This is the other base case of Lemma 6.2. -/
theorem transform_derivative_pos_of_odd (w : ℝ → ℝ) (hw : Continuous w)
    (hwpos : ∀ t, 0 < w t) (q : ℝ[X]) {n : ℕ}
    (hn : Odd n) (hi : MomentsIntegrable w q n)
    (hq0 : q ≠ 0) (hqpos : ∀ t, 0 ≤ q.eval t) (x : ℝ) :
    0 < (transform w q n).derivative.eval x := by
  obtain ⟨m,rfl⟩ := hn
  have hi' : MomentsIntegrable w q (2*m) := fun j hj => hi j (by omega)
  have hp := transform_pos_of_even w hw hwpos q (show Even (2*m) from ⟨m, by omega⟩) hi' hq0 hqpos x
  rw [transform_derivative, Polynomial.eval_C_mul]
  exact mul_pos (by positivity) hp

/-- An odd transform of a nonnegative nonzero density has at most one real
root, including multiplicity. -/
theorem transform_card_roots_le_one_of_odd (w : ℝ → ℝ) (hw : Continuous w)
    (hwpos : ∀ t, 0 < w t) (q : ℝ[X]) {n : ℕ}
    (hn : Odd n) (hi : MomentsIntegrable w q n)
    (hq0 : q ≠ 0) (hqpos : ∀ t, 0 ≤ q.eval t) :
    (transform w q n).roots.card ≤ 1 := by
  classical
  let P := transform w q n
  have hd (x : ℝ) : 0 < P.derivative.eval x :=
    transform_derivative_pos_of_odd w hw hwpos q hn hi hq0 hqpos x
  have hm : StrictMono (fun x : ℝ => P.eval x) :=
    strictMono_of_deriv_pos (fun x => by rw [Polynomial.deriv]; exact hd x)
  have hmult (x : ℝ) : P.rootMultiplicity x ≤ 1 := by
    have h := Polynomial.rootMultiplicity_sub_one_le_derivative_rootMultiplicity P x
    rw [Polynomial.rootMultiplicity_eq_zero (show ¬P.derivative.IsRoot x from
      ne_of_gt (hd x))] at h
    omega
  have hnodup : P.roots.Nodup :=
    Multiset.nodup_iff_count_le_one.mpr (fun x => by rw [Polynomial.count_roots]; exact hmult x)
  rw [← Multiset.toFinset_card_of_nodup hnodup]
  apply Finset.card_le_one.mpr
  intro a ha b hb
  apply hm.injective
  have ha0 := (Polynomial.mem_roots'.mp (Multiset.mem_toFinset.mp ha)).2
  have hb0 := (Polynomial.mem_roots'.mp (Multiset.mem_toFinset.mp hb)).2
  exact ha0.trans hb0.symm


/-- Scaling the density scales every moment and the transform. -/
theorem moment_C_mul (w : ℝ → ℝ) (q : ℝ[X]) (a : ℝ) (j : ℕ) :
    moment w (C a*q) j = a*moment w q j := by
  unfold moment
  simp only [eval_mul,eval_C]
  have he : (fun t : ℝ => t^j*(a*q.eval t)*w t) =
      fun t => a*(t^j*q.eval t*w t) := by funext t; ring
  rw [he, integral_const_mul]

theorem transform_C_mul (w : ℝ → ℝ) (q : ℝ[X]) (a : ℝ) (n : ℕ) :
    transform w (C a*q) n = C a*transform w q n := by
  ext k
  by_cases hk : k ≤ n
  · rw [transform_coeff w _ hk, Polynomial.coeff_C_mul,transform_coeff w q hk,
      moment_C_mul]
    ring
  · rw [Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((transform_natDegree_le w (C a*q) n).trans_lt (Nat.lt_of_not_ge hk)),
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((transform_natDegree_le w q n).trans_lt (Nat.lt_of_not_ge hk)),mul_zero]

theorem MomentsIntegrable.C_mul {w : ℝ → ℝ} {q : ℝ[X]} {n : ℕ}
    (hi : MomentsIntegrable w q n) (a : ℝ) : MomentsIntegrable w (C a*q) n := by
  intro j hj
  have he : (fun t : ℝ => t^j*(C a*q).eval t*w t) =
      fun t => a*(t^j*q.eval t*w t) := by funext t; simp only [eval_mul,eval_C]; ring
  rw [he]
  exact (hi j hj).const_mul a

/-- The density in the Pólya–Schoenberg induction step. -/
def reducedDensity (m : ℕ) (c : ℝ) (q : ℝ[X]) : ℝ[X] :=
  C (m : ℝ) * (X-C c) * q

@[simp] theorem reducedDensity_eval (m : ℕ) (c : ℝ) (q : ℝ[X]) (t : ℝ) :
    (reducedDensity m c q).eval t = (m : ℝ) * (t-c) * q.eval t := by
  simp [reducedDensity]

theorem MomentsIntegrable.mono {w : ℝ → ℝ} {q : ℝ[X]} {n m : ℕ}
    (hi : MomentsIntegrable w q n) (hm : m ≤ n) : MomentsIntegrable w q m :=
  fun j hj => hi j (hj.trans hm)

/-- Integrability is preserved by the simultaneous degree-lowering and
sign-change-removing operation of Lemma 6.2(d). -/
theorem reducedDensity_integrable (w : ℝ → ℝ) (q : ℝ[X]) (n : ℕ) (c : ℝ)
    (hi : MomentsIntegrable w q (n+1)) :
    MomentsIntegrable w (reducedDensity (n+1) c q) n := by
  intro j hj
  have he : (fun t : ℝ => t^j*(reducedDensity (n+1) c q).eval t*w t) =
      fun t => (n+1 : ℝ)*((t^(j+1)*q.eval t*w t)-c*(t^j*q.eval t*w t)) := by
    funext t
    simp only [reducedDensity_eval,pow_succ,Nat.cast_add,Nat.cast_one]
    ring
  rw [he]
  exact ((hi (j+1) (by omega)).sub ((hi j (by omega)).const_mul c)).const_mul _

/-- Moment recursion for the modified density. -/
theorem moment_reducedDensity (w : ℝ → ℝ) (q : ℝ[X]) (m j : ℕ) (c : ℝ)
    (hi : MomentsIntegrable w q (j+1)) :
    moment w (reducedDensity m c q) j =
      (m : ℝ)*(moment w q (j+1)-c*moment w q j) := by
  unfold moment
  have he : (fun t : ℝ => t^j*(reducedDensity m c q).eval t*w t) =
      fun t => (m : ℝ)*((t^(j+1)*q.eval t*w t)-c*(t^j*q.eval t*w t)) := by
    funext t
    simp only [reducedDensity_eval,pow_succ]
    ring
  rw [he,integral_const_mul,integral_sub (hi (j+1) le_rfl)
    ((hi j (Nat.le_succ j)).const_mul c),integral_const_mul]

/-- The exact polar-derivative identity in Lemma 6.2(d). -/
theorem reducedDensity_transform (w : ℝ → ℝ) (q : ℝ[X]) (n : ℕ) (c : ℝ)
    (hi : MomentsIntegrable w q (n+1)) :
    transform w (reducedDensity (n+1) c q) n =
      (X-C c)*(transform w q (n+1)).derivative -
        C (n+1 : ℝ)*transform w q (n+1) := by
  apply Polynomial.funext
  intro x
  rw [transform_eval w _ n (reducedDensity_integrable w q n c hi) x]
  have he : (fun t : ℝ => (x-t)^n*(reducedDensity (n+1) c q).eval t*w t) =
      fun t => ((x-c)*(n+1 : ℝ))*((x-t)^n*q.eval t*w t) -
        (n+1 : ℝ)*((x-t)^(n+1)*q.eval t*w t) := by
    funext t
    simp only [reducedDensity_eval, pow_succ, Nat.cast_add, Nat.cast_one]
    ring
  rw [he, integral_sub
    ((transform_integrable w q n (hi.mono (Nat.le_succ n)) x).const_mul _)
    ((transform_integrable w q (n+1) hi x).const_mul _)]
  simp only [integral_const_mul, eval_sub, eval_mul, eval_X, eval_C,
    transform_derivative, ← transform_eval w q n (hi.mono (Nat.le_succ n)) x,
    ← transform_eval w q (n+1) hi x]
  ring

end MixedLoewner.KernelMoment
