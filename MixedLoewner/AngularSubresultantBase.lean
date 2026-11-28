import MixedLoewner.AngularScaledMinors

/-! Coefficient rows of differential operators, starting at their formal top
order and extending downwards. The leading zero in a delayed row lowers
the order by one. Two rows in a minor are measured from the same top order. -/

noncomputable section
open Matrix
namespace MixedLoewner.AngularSubresultant

abbrev Row := ℕ → ℝ → ℝ

def prolong (p : Row) : Row
  | 0 => p 0
  | j+1 => fun t => p (j+1) t + deriv (p j) t

def prolongN (q : ℕ) (p : Row) : Row := prolong^[q] p

def delay (p : Row) : Row
  | 0 => 0
  | j+1 => p j

def scale (a : ℝ → ℝ) (p : Row) : Row := fun j t => a t * p j t

def minorMatrix (k : ℕ) (p q : Row) (t : ℝ) :
    Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  fun i j => Sum.elim
    (fun r : Fin k => if r.val ≤ (finSumFinEquiv j).val then
      prolongN (k-1-r.val) p ((finSumFinEquiv j).val-r.val) t else 0)
    (fun r : Fin k => if r.val ≤ (finSumFinEquiv j).val then
      prolongN (k-1-r.val) q ((finSumFinEquiv j).val-r.val) t else 0) i

def delta (k : ℕ) (p q : Row) (t : ℝ) := (minorMatrix k p q t).det

@[simp] theorem delay_zero (p : Row) : delay p 0 = 0 := rfl
@[simp] theorem delay_succ (p : Row) (j : ℕ) : delay p (j+1) = p j := rfl

@[simp] theorem prolongN_zero (p : Row) : prolongN 0 p = p := rfl

theorem prolongN_succ (n : ℕ) (p : Row) :
    prolongN (n+1) p = prolong (prolongN n p) := by
  exact Function.iterate_succ_apply' _ _ _

@[simp] theorem prolong_delay (p : Row) : prolong (delay p) = delay (prolong p) := by
  funext j t
  match j with
  | 0 => rfl
  | 1 => simp [prolong,delay]
  | j+2 => rfl

@[simp] theorem prolongN_delay (n : ℕ) (p : Row) :
    prolongN n (delay p) = delay (prolongN n p) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prolongN_succ,prolongN_succ,ih,prolong_delay]

end MixedLoewner.AngularSubresultant
