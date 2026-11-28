import Std

/-!
# Recentring estimates on a common Puiseux grid

All exponents are multiplied by a common denominator `e`. The special
constant `1` in a Puiseux *exponent* thus becomes `e`; ranks are unscaled.
The coefficient type is arbitrary. Only the two zero laws of addition are
used, so the argument works in particular for real coefficients. No analytic
expansions are asserted to exist here: the two columns of (M5) and their
orders are the inputs to this module.

The module proves the arithmetic of the two correction columns in (M5),
the coefficient and weight comparison (M6) at a tie or a derivative exit,
and the strict weight gap on every finer chart. A coefficient can vanish at
a tie, in which case the theorem about a surviving coefficient does not apply.
-/

namespace MixedLoewner.Transfer

def inputOrder (e h p r : Int) : Int :=
  h + (r + 1) * p - (r + r + 1) * e

def oldOrder (w p r : Int) : Int := w - r * p

theorem inputColumnOrder (e d h p l r : Int) :
    h + (d-l)*p - (d+r-l)*e =
    inputOrder e h p r + (d-1-r-l)*(p-e) := by
  simp only [inputOrder, Int.mul_sub, Int.sub_mul, Int.add_mul, Int.one_mul] <;> omega

theorem oldColumnOrder (e w p a r : Int) :
    w - a*p - (r-a)*e = oldOrder w p r + (r-a)*(p-e) := by
  simp only [oldOrder, Int.mul_sub, Int.sub_mul] <;> omega

theorem inputColumnStrict {e d h p l r : Int} (hp : e < p) (hl : l < d-1-r) :
    inputOrder e h p r < h + (d-l)*p - (d+r-l)*e := by
  rw [inputColumnOrder]
  have pos := Int.mul_pos (show 0 < d-1-r-l by omega) (show 0 < p-e by omega)
  omega

theorem oldColumnStrict {e w p a r : Int} (hp : e < p) (ha : a < r) :
    oldOrder w p r < w - a*p - (r-a)*e := by
  rw [oldColumnOrder]
  have pos := Int.mul_pos (show 0 < r-a by omega) (show 0 < p-e by omega)
  omega

theorem derivativeGap (e h p k t : Int) :
    inputOrder e h p (k+t) - (inputOrder e h p k - t*p) =
      t*(p-e) + t*(p-e) := by
  simp only [inputOrder, Int.mul_sub, Int.add_mul, Int.one_mul] <;> omega

theorem chartGap (s p q k t r : Int) :
    s - (r-k)*p + r*q - (s - t*p + (k+t)*q) = (r-(k+t))*(q-p) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.add_mul] <;> omega

theorem initializationGap (e h p q r L : Int) :
    (inputOrder e h p r + r*q) - (inputOrder e h p L + L*q) =
      (r-L)*(p+q-(e+e)) := by
  simp only [inputOrder, Int.mul_sub, Int.mul_add, Int.sub_mul, Int.add_mul,
    Int.one_mul] <;> omega

universe u

/-- No ordering of the coefficients is needed to preserve the coefficient
itself. This also avoids any convention for the sign of zero. -/
structure Coefficients (C : Type u) where
  zero : C
  add : C → C → C
  zero_add : ∀ c, add zero c = c
  add_zero : ∀ c, add c zero = c

abbrev Series (C : Type u) := Int → C

/-- All coefficients below `n` vanish. -/
def StartsAt {C : Type u} (A : Coefficients C) (f : Series C) (n : Int) : Prop :=
  ∀ i, i < n → f i = A.zero

/-- The coefficient at the lower bound is specified, possibly as zero. -/
def AtOrder {C : Type u} (A : Coefficients C) (f : Series C) (n : Int) (c : C) : Prop :=
  StartsAt A f n ∧ f n = c

def plus {C : Type u} (A : Coefficients C) (f g : Series C) : Series C :=
  fun i => A.add (f i) (g i)

/-- Effect on exponents of multiplication by `x^n`, in grid units. -/
def shift {C : Type u} (f : Series C) (n : Int) : Series C := fun i => f (i-n)

private theorem combineBounds {C : Type u} {A : Coefficients C} {f g : Series C}
    {a b s : Int} (hf : StartsAt A f a) (hg : StartsAt A g b)
    (ha : s ≤ a) (hb : s ≤ b) : StartsAt A (plus A f g) s := by
  intro i hi
  simp only [plus, hf i (by omega), hg i (by omega), A.zero_add]

private theorem shiftCoefficient {C : Type u} {A : Coefficients C} {f : Series C}
    {w n : Int} {c : C} (hf : AtOrder A f w c) : AtOrder A (shift f n) (w+n) c := by
  constructor
  · intro i hi
    exact hf.1 (i-n) (by omega)
  · change f (w+n-n) = c
    rw [show w+n-n = w by omega]
    exact hf.2

/-- The two functions giving the input and old-output columns of (M5),
together with their analytic order bounds. Ranks are integers, allowing
the algebra to be stated without casts; relevant indices are `0 ≤ r < d`. -/
structure Columns (C : Type u) (A : Coefficients C) (e h p w d : Int) where
  input : Int → Series C
  old : Int → Series C
  input_bound : ∀ r, 0 ≤ r → r < d → StartsAt A (input r) (inputOrder e h p r)
  old_bound : ∀ r, 0 ≤ r → r < d → StartsAt A (old r) (oldOrder w p r)

namespace Columns

variable {C : Type u} {A : Coefficients C} {e h p w d : Int}
variable (cols : Columns C A e h p w d)

def trace (r : Int) : Series C := plus A (cols.input r) (cols.old r)
def fine (q r : Int) : Series C := shift (cols.trace r) (r*q)

/-- At rank `k`, columns of the same weight add; columns of strictly
larger weight contribute zero. This formula includes exact cancellation. -/
theorem firstCoefficient {k s : Int} (hk : 0 ≤ k) (hkd : k < d)
    (hs : s ≤ inputOrder e h p k) (ho : s ≤ oldOrder w p k)
    (ci co : C) (hi : cols.input k (inputOrder e h p k) = ci)
    (hj : cols.old k (oldOrder w p k) = co) :
    AtOrder A (cols.trace k) s
      (A.add (if s = inputOrder e h p k then ci else A.zero)
             (if s = oldOrder w p k then co else A.zero)) := by
  constructor
  · exact combineBounds (cols.input_bound k hk hkd) (cols.old_bound k hk hkd) hs ho
  · have H : cols.input k s = (if s = inputOrder e h p k then ci else A.zero) := by
      by_cases heq : s = inputOrder e h p k
      · simpa [heq] using hi
      · simpa [heq] using cols.input_bound k hk hkd s (by omega)
    have J : cols.old k s = (if s = oldOrder w p k then co else A.zero) := by
      by_cases heq : s = oldOrder w p k
      · simpa [heq] using hj
      · simpa [heq] using cols.old_bound k hk hkd s (by omega)
    change A.add (cols.input k s) (cols.old k s) = _
    rw [H, J]

/-- Higher raw traces have order at least `s-(r-k)*p` before the fine shift. -/
theorem higherOrder {k s r : Int} (hp : e ≤ p) (hk : 0 ≤ k) (hkr : k ≤ r) (hrd : r < d)
    (hs : s ≤ inputOrder e h p k) (ho : s ≤ oldOrder w p k) :
    StartsAt A (cols.trace r) (s-(r-k)*p) := by
  have hn := Int.mul_nonneg (show 0 ≤ r-k by omega) (show 0 ≤ p-e by omega)
  have g := derivativeGap e h p k (r-k)
  rw [show k+(r-k) = r by omega] at g
  have beforeOld : oldOrder w p r = oldOrder w p k - (r-k)*p := by
    simp only [oldOrder, Int.sub_mul] <;> omega
  apply combineBounds (cols.input_bound r (by omega) hrd) (cols.old_bound r (by omega) hrd)
  · omega
  · omega

/-- At a nonzero derivative exit `t>0`, the old output column supplies the
whole coefficient: the input column is strictly later by the derivative gap. -/
theorem derivativeCoefficient {k s t : Int} (hp : e < p) (hk : 0 ≤ k) (ht : 0 < t)
    (hrd : k+t < d) (hs : s ≤ inputOrder e h p k) (ho : s = oldOrder w p k)
    (c : C) (hc : cols.old (k+t) (oldOrder w p (k+t)) = c) :
    AtOrder A (cols.trace (k+t)) (s-t*p) c := by
  have g := derivativeGap e h p k t
  have hn := Int.mul_pos ht (show 0 < p-e by omega)
  have later : s-t*p < inputOrder e h p (k+t) := by omega
  have oldEq : oldOrder w p (k+t) = s-t*p := by
    rw [ho]
    simp only [oldOrder, Int.add_mul] <;> omega
  constructor
  · exact combineBounds (cols.input_bound (k+t) (by omega) hrd)
      (cols.old_bound (k+t) (by omega) hrd) (by omega) (by omega)
  · change A.add (cols.input (k+t) (s-t*p)) (cols.old (k+t) (s-t*p)) = c
    rw [cols.input_bound (k+t) (by omega) hrd _ later, A.zero_add, ← oldEq, hc]

/-- A rank has a nonzero coefficient on the fine chart and every higher
rank vanishes through and including that exponent. -/
def Witness (q L n : Int) (c : C) : Prop :=
  c ≠ A.zero ∧ AtOrder A (cols.fine q L) n c ∧
    ∀ r, L < r → r < d → ∀ i, i ≤ n → cols.fine q r i = A.zero

/-- Order-and-coefficient part of (M6) on any finer chart. Supply the rank
coefficient from `firstCoefficient` (t=0) or `derivativeCoefficient` (t>0). -/
theorem recenter {pFine k s t : Int} (hp : e ≤ p) (hq : p < pFine)
    (hk : 0 ≤ k) (ht : 0 ≤ t) (hs : s ≤ inputOrder e h p k) (ho : s ≤ oldOrder w p k)
    (c : C) (hc : c ≠ A.zero) (hcoeff : AtOrder A (cols.trace (k+t)) (s-t*p) c) :
    cols.Witness pFine (k+t) (s-t*p+(k+t)*pFine) c := by
  refine ⟨hc, shiftCoefficient hcoeff, ?_⟩
  intro r hr hrd i hi
  have g := chartGap s p pFine k t r
  have pos := Int.mul_pos (show 0 < r-(k+t) by omega) (show 0 < pFine-p by omega)
  exact cols.higherOrder hp hk (by omega) hrd hs ho (i-r*pFine) (by omega)

/-- Direct value exit. The side-condition tests the *sum* of the two
eligible coefficients at a tie. -/
theorem valueExit {pFine k s : Int} (hp : e ≤ p) (hq : p < pFine)
    (hk : 0 ≤ k) (hkd : k < d) (hs : s ≤ inputOrder e h p k) (ho : s ≤ oldOrder w p k)
    (ci co : C) (hi : cols.input k (inputOrder e h p k) = ci)
    (hj : cols.old k (oldOrder w p k) = co)
    (c : C) (heq : c = A.add (if s = inputOrder e h p k then ci else A.zero)
             (if s = oldOrder w p k then co else A.zero)) (hc : c ≠ A.zero) :
    cols.Witness pFine k (s+k*pFine) c := by
  have hraw : AtOrder A (cols.trace k) s c := by
    rw [heq]
    exact cols.firstCoefficient hk hkd hs ho ci co hi hj
  simpa using cols.recenter (t := 0) hp hq hk (by omega) hs ho c hc (by simpa using hraw)

/-- Direct derivative exit. At a positive derivative rank increment, the
old-output coefficient alone survives, and all higher ranks occur later. -/
theorem derivativeExit {pFine k s t : Int} (hp : e < p) (hq : p < pFine)
    (hk : 0 ≤ k) (ht : 0 < t) (hrd : k+t < d) (hs : s ≤ inputOrder e h p k)
    (ho : s = oldOrder w p k) (c : C) (hc : c ≠ A.zero)
    (hj : cols.old (k+t) (oldOrder w p (k+t)) = c) :
    cols.Witness pFine (k+t) (s-t*p+(k+t)*pFine) c :=
  cols.recenter (by omega) hq hk (by omega) hs (by omega) c hc
    (cols.derivativeCoefficient hp hk ht hrd hs ho c hj)

end Columns
end MixedLoewner.Transfer
