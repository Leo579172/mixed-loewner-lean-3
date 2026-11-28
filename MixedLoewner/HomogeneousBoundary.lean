import MixedLoewner.Index
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic

/-!
# Local Taylor recurrence and the homogeneous boundary estimate

A comparison of real jets has the coefficient equation for
`F = G' + aG - λH`, with `λ(0)>0`, at a zero of `G`. All coefficients
may be divided by the first nonzero coefficient of `G`, so this
coefficient is normalized to one. This positive *relative* sign convention
leaves the signs of `FG` and `GH` unchanged, even if the divisor is negative.
The proofs use the formal convolution of coefficient sequences and allow the
leading terms of `G'` and `λH` to cancel.

The final finite summation explicitly assumes the boundary winding
intersection formula and the count of forced derivative-dominated sites in
the angular differential chain. These are not asserted as Lean axioms.
-/

open scoped BigOperators

namespace MixedLoewner.HomogeneousBoundary

def HasOrder (c : ℕ → ℝ) (n : ℕ) : Prop :=
  (∀ j < n, c j = 0) ∧ c n ≠ 0

noncomputable def convolution (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), a (n-j) * b j

private theorem convolution_below {b : ℕ → ℝ} {n : ℕ} (hb : HasOrder b n)
    (a : ℕ → ℝ) {j : ℕ} (low : j < n) : convolution a b j = 0 := by
  unfold convolution
  apply Finset.sum_eq_zero
  intro t ht
  have ht' := Finset.mem_range.mp ht
  rw [hb.1 t (by omega), mul_zero]

private theorem convolution_first {b : ℕ → ℝ} {n : ℕ} (hb : HasOrder b n)
    (a : ℕ → ℝ) : convolution a b n = a 0 * b n := by
  unfold convolution
  rw [Finset.sum_eq_single n]
  · simp
  · intro t ht htn
    have ht' := Finset.mem_range.mp ht
    rw [hb.1 t (by omega), mul_zero]
  · simp

private theorem order_eq {f : ℕ → ℝ} {v j : ℕ} (hf : HasOrder f v)
    (small : ∀ i < j, f i = 0) (first : f j ≠ 0) : v = j := by
  by_contra notEq
  rcases lt_or_gt_of_ne notEq with h | h
  · exact hf.2 (small v h)
  · exact first (hf.1 j h)

/-- `r+1` is the order of `G` and `h,v` are the orders of `H,F`. -/
structure Site where
  F : ℕ → ℝ
  G : ℕ → ℝ
  H : ℕ → ℝ
  a : ℕ → ℝ
  lambdaC : ℕ → ℝ
  r : ℕ
  h : ℕ
  v : ℕ
  F_order : HasOrder F v
  G_order : HasOrder G (r+1)
  H_order : HasOrder H h
  G_normalized : G (r+1) = 1
  lambdaPos : 0 < lambdaC 0
  recurrence : ∀ j, F j = ((j+1 : ℕ) : ℝ) * G (j+1) +
    convolution a G j - convolution lambdaC H j

private theorem Site.early_zero (s : Site) {j : ℕ} (jr : j < s.r) (jh : j < s.h) :
    s.F j = 0 := by
  rw [s.recurrence j, s.G_order.1 (j+1) (by omega),
    convolution_below s.G_order _ (by omega), convolution_below s.H_order _ jh]
  simp

/-- Twice the signed crossing correction of a real product whose second
factor's leading coefficient is normalized to be positive. -/
noncomputable def jump (v l : ℕ) (lead : ℝ) : ℤ :=
  if (v + l) % 2 = 1 then (if 0 < lead then 1 else -1) else 0

noncomputable def topTerm (v l : ℕ) (lead : ℝ) : ℤ :=
  (if v < l then jump v l lead else 0) - ((min v l : ℕ) : ℤ)

noncomputable def bottomTerm (h l : ℕ) (lead : ℝ) : ℤ :=
  -(if h < l then jump h l lead else 0) - ((min h l : ℕ) : ℤ)

noncomputable def Site.gain (s : Site) : ℤ :=
  topTerm s.v (s.r+1) (s.F s.v) - bottomTerm s.h (s.r+1) (s.H s.h)

/-- The two-winding gain in one comparison is nonnegative.  When `H` has
order at least that of `G`, a full turn (two doubled units) is gained. -/
theorem site_gain_bound (s : Site) :
    (if s.r < s.h then (2:ℤ) else 0) ≤ s.gain := by
  have denom : (0 : ℝ) < ((s.r+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases lt_trichotomy s.h s.r with less | equal | greater
  · have lead : s.F s.h = -(s.lambdaC 0 * s.H s.h) := by
      rw [s.recurrence s.h, s.G_order.1 _ (by omega),
        convolution_below s.G_order _ (by omega), convolution_first s.H_order]
      simp
    have prodNe := mul_ne_zero (ne_of_gt s.lambdaPos) s.H_order.2
    have same : s.v = s.h := order_eq s.F_order
      (fun j hj => s.early_zero (by omega) hj) (lead ▸ neg_ne_zero.mpr prodNe)
    have short : s.h < s.r + 1 := by omega
    have notGreater : ¬ s.r < s.h := by omega
    simp only [Site.gain, topTerm, bottomTerm, same, lead, short, notGreater, if_true, if_false]
    by_cases parity : (s.h + (s.r+1)) % 2 = 1
    · rcases lt_or_gt_of_ne s.H_order.2 with neg | pos
      · have hp := neg_pos.mpr (mul_neg_of_pos_of_neg s.lambdaPos neg)
        simp [jump, parity, hp, not_lt_of_gt neg]
      · have hn := neg_neg_of_pos (mul_pos s.lambdaPos pos)
        simp [jump, parity, pos, not_lt_of_gt hn]
    · simp [jump, parity]
  · have lead : s.F s.r = ((s.r+1 : ℕ) : ℝ) - s.lambdaC 0 * s.H s.h := by
      rw [s.recurrence s.r, s.G_normalized, convolution_below s.G_order _ (by omega),
        ← equal, convolution_first s.H_order]
      simp
    have small (j : ℕ) (hj : j < s.r) := s.early_zero hj (by omega)
    have notGreater : ¬ s.r < s.h := by omega
    have short : s.h < s.r+1 := by omega
    have parR : (s.r + (s.r+1)) % 2 = 1 := by omega
    have parH : (s.h + (s.r+1)) % 2 = 1 := by omega
    by_cases cancelled : s.F s.r = 0
    · have vhigh : s.r + 1 ≤ s.v := by
        by_contra failure
        have below : s.v ≤ s.r := by omega
        rcases lt_or_eq_of_le below with lt | eq
        · exact s.F_order.2 (small _ lt)
        · exact s.F_order.2 (eq ▸ cancelled)
      have pos : 0 < s.H s.h := by
        have mulEq : s.lambdaC 0 * s.H s.h = ((s.r+1 : ℕ) : ℝ) := by
          apply Eq.symm
          apply sub_eq_zero.mp
          exact lead.symm.trans cancelled
        have mulPos : 0 < s.lambdaC 0 * s.H s.h := mulEq.symm ▸ denom
        exact pos_of_mul_pos_right mulPos s.lambdaPos.le
      simp only [Site.gain, topTerm, bottomTerm, notGreater, if_false, not_lt_of_ge vhigh,
        min_eq_right vhigh, short, if_true, min_eq_left short.le, jump, parH, pos]
      omega
    · have same := order_eq s.F_order small cancelled
      rcases lt_or_gt_of_ne s.H_order.2 with neg | pos
      · have fp : 0 < s.F s.r := by
          rw [lead]
          exact sub_pos.mpr (lt_trans (mul_neg_of_pos_of_neg s.lambdaPos neg) denom)
        simp [Site.gain, topTerm, bottomTerm, same, equal, notGreater, jump, parR, fp,
          show ¬ 0 < s.H s.r by simpa only [← equal] using not_lt_of_gt neg]
      · have hp : 0 < s.H s.r := equal ▸ pos
        by_cases fp : 0 < s.F s.r <;>
          simp [Site.gain, topTerm, bottomTerm, same, equal, jump, parR, hp, fp]
  · have lead : s.F s.r = ((s.r+1 : ℕ) : ℝ) := by
      rw [s.recurrence s.r, s.G_normalized, convolution_below s.G_order _ (by omega),
        convolution_below s.H_order _ greater]
      simp
    have same := order_eq s.F_order
      (fun j hj => s.early_zero hj (by omega)) (lead ▸ ne_of_gt denom)
    have parR : (s.r + (s.r+1)) % 2 = 1 := by omega
    have high : s.r+1 ≤ s.h := by omega
    have denom' : 0 < (s.r : ℝ) + 1 := by simpa only [Nat.cast_add, Nat.cast_one] using denom
    simp [Site.gain, topTerm, bottomTerm, same, greater, lead, jump, parR, denom',
      not_lt_of_ge high, min_eq_right high]
    omega

/-- The bottom pair `f' + af, f` at a root of order `r+1` contributes
`2-(r+1)` to twice the winding.  Its leading relative derivative is `r+1`. -/
theorem bottom_pair_credit (r : ℕ) :
    topTerm r (r+1) ((r+1 : ℕ) : ℝ) = 2 - ((r+1 : ℕ) : ℤ) := by
  have hp : (r + (r+1)) % 2 = 1 := by omega
  have hs : 0 < (r : ℝ) + 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using (Nat.cast_pos.mpr (show 0 < r+1 by omega) :
      (0 : ℝ) < ((r+1 : ℕ) : ℝ))
  simp [topTerm, jump, hp, hs]
  omega

noncomputable def gainSum : List Site → ℤ
  | [] => 0
  | s :: ss => s.gain + gainSum ss

def forcedCount : List Site → ℤ
  | [] => 0
  | s :: ss => (if s.r < s.h then 1 else 0) + forcedCount ss

theorem total_gain (sites : List Site) : 2 * forcedCount sites ≤ gainSum sites := by
  induction sites with
  | nil => simp [gainSum, forcedCount]
  | cons s ss ih =>
    have bound := site_gain_bound s
    by_cases hf : s.r < s.h <;> simp [gainSum, forcedCount, hf] at bound ⊢ <;> omega

def baseCredit (t : Index.Tangent) : ℤ := 2 - (t.multiplicity : ℤ)

def requiredSteps (d : ℕ) (t : Index.Tangent) : ℤ :=
  ((min (d-1) (t.multiplicity-1) : ℕ) : ℤ)

/-- Count the antipodal bottom contribution and subsequent gains of a tangent
line to recover the piecewise term in the homogeneous boundary estimate. -/
theorem line_credit (d : ℕ) (t : Index.Tangent) (orderPos : 0 < d)
    (multPos : 0 < t.multiplicity) :
    baseCredit t + 2 * requiredSteps d t = t.boundaryCredit d := by
  by_cases h : t.multiplicity ≤ d <;>
    simp only [baseCredit, requiredSteps, Index.Tangent.boundaryCredit, h, if_true, if_false] <;>
    omega

theorem sum_credit (ts : List Index.Tangent) (d : ℕ) (orderPos : 0 < d)
    (multPos : ∀ t ∈ ts, 0 < t.multiplicity) :
    Index.tangentSum baseCredit ts + 2 * Index.tangentSum (requiredSteps d) ts =
    Index.tangentSum (fun t => t.boundaryCredit d) ts := by
  induction ts with
  | nil => simp [Index.tangentSum]
  | cons t ts ih =>
    have line := line_credit d t orderPos (multPos t (by simp))
    have tail := ih (fun u hu => multPos u (by simp [hu]))
    simp only [Index.tangentSum]
    omega

/-- The geometric data still needed for (I3): the exact winding decomposition
along the Euclidean chain and at least two antipodal copies of each mandatory
order comparison. All sites in the list carry actual real Taylor coefficient
sequences satisfying the differential recurrence. -/
structure AngularData (ts : List Index.Tangent) (d : ℕ) (displacedWinding : ℤ) where
  sites : List Site
  multiplicities_pos : ∀ t ∈ ts, 0 < t.multiplicity
  index_identity : 2 * (displacedWinding + (d : ℤ)) =
    2 * Index.tangentSum baseCredit ts + gainSum sites
  mandatory_steps : 2 * Index.tangentSum (requiredSteps d) ts ≤ forcedCount sites

theorem AngularData.boundary_bound {ts : List Index.Tangent} {d : ℕ}
    {displacedWinding : ℤ} (c : AngularData ts d displacedWinding) (orderPos : 0 < d) :
    -(d : ℤ) + Index.tangentSum (fun t => t.boundaryCredit d) ts ≤ displacedWinding := by
  have credit := sum_credit ts d orderPos c.multiplicities_pos
  have gains := total_gain c.sites
  have stages := c.mandatory_steps
  have winding := c.index_identity
  omega

end MixedLoewner.HomogeneousBoundary
