import Std

/-!
# Real input branches on a single tangent ray

This module formalizes the discrete implications (R2) and (R1). A row
records the orders of the successive derivatives of one input face at a
fixed real position. Given the signs of the successive products along the
ordered real line, the signed jumps are computed here, not supplied as an
inequality. The calculus and Puiseux results that construct valid rows and
separate packets are hypotheses of the final theorem.
-/

namespace MixedLoewner.Ray

/-- Zero multiplicity also represents a point at which the polynomial does not vanish. -/
def weight (level multiplicity : Nat) (charge : Int) : Int :=
  if multiplicity = 0 then 0
  else if multiplicity ≤ level then -(multiplicity : Int)
  else charge - (level : Int)

/-- Indicator of the positive sign. Differences of these indicators are half-jumps. -/
def positive (s : Bool) : Int := if s then 1 else 0

def jump (left right : Bool) : Int := positive right - positive left

/-- The right sign of the product is positive exactly when the signs match. -/
def exitJump (multiplicity : Nat) (signsMatch : Bool) : Int :=
  if multiplicity % 2 = 1 then (if signsMatch then 1 else -1) else 0

theorem jump_ge_neg_one (a b : Bool) : -1 ≤ jump a b := by
  cases a <;> cases b <;> decide

/--
The possible local behaviors of two consecutive polynomials Aᵢ=Aᵢ₊₁'.
The last constructor carries the signed estimate obtained at a terminating
input site, including the level-one calculation when i=0. It is separate
from the ray estimate for recursive input packets.
-/
inductive DerivativeStep (level : Nat) (charge : Int) : Nat → Nat → Int → Prop where
  | regular : DerivativeStep level charge 0 0 0
  | primitive (m : Nat) : DerivativeStep level charge m (m+1) 1
  | shortExit (m : Nat) (j : Int) (root : 0 < m) (small : m ≤ level)
      (lower : -1 ≤ j) : DerivativeStep level charge m 0 j
  | signedExit (m : Nat) (matchSigns : Bool) (deep : level < m)
      (terminal : charge ≤ (level : Int) + exitJump m matchSigns) :
      DerivativeStep level charge m 0 (exitJump m matchSigns)

/-- Pointwise derivative comparison (R2), with the two multiplicity regimes explicit. -/
theorem derivative_weight_le {i m n : Nat} {c j : Int}
    (h : DerivativeStep i c m n j) : weight i m c - weight (i+1) n c ≤ j := by
  cases h with
  | regular => simp [weight]
  | primitive =>
    by_cases hz : m = 0
    · subst m
      simp [weight]
    · by_cases hs : m ≤ i
      · have hs' : m+1 ≤ i+1 := by omega
        have hn : m+1 ≠ 0 := by omega
        simp [weight, hz, hn, hs, hs']
        <;> omega
      · have hs' : ¬ m+1 ≤ i+1 := by omega
        have hn : m+1 ≠ 0 := by omega
        simp [weight, hz, hn, hs, hs']
        <;> omega
  | shortExit =>
    have hs : m ≤ i := by omega
    have hn : m ≠ 0 := by omega
    simp [weight, hn, hs]
    omega
  | signedExit =>
    have hn : m ≠ 0 := by omega
    have hs : ¬ m ≤ i := by omega
    simp [weight, hn, hs]
    omega

/-- The data at one real location on a chart, across all derivative levels. -/
structure Site where
  order : Nat → Nat
  charge : Int
  realSheets : Nat
  /-- Right sign of AᵢAᵢ₊₁ just past this location. -/
  rightPositive : Nat → Bool

def sumBy {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: xs => f x + sumBy f xs

def totalWeight (i : Nat) (xs : List Site) : Int :=
  sumBy (fun s => weight i (s.order i) s.charge) xs

def realCount (xs : List Site) : Int :=
  sumBy (fun s => (s.realSheets : Int)) xs

/--
Starting with left sign s, consume the ordered union of all real root sites.
Each product has positive exterior sign at +infinity. At -infinity its
exterior sign is negative because AᵢAᵢ₊₁=Aᵢ₊₁'Aᵢ₊₁.
-/
def ValidRow (i : Nat) (left : Bool) : List Site → Prop
  | [] => left = true
  | s :: xs =>
    DerivativeStep i s.charge (s.order i) (s.order (i+1))
      (jump left (s.rightPositive i)) ∧ ValidRow i (s.rightPositive i) xs

/-- The interior signs cancel exactly when (R2) is summed along the real line. -/
theorem row_bound (i : Nat) (xs : List Site) (left : Bool)
    (h : ValidRow i left xs) :
    totalWeight i xs - totalWeight (i+1) xs ≤ 1 - positive left := by
  induction xs generalizing left with
  | nil =>
    change left = true at h
    subst left
    simp [totalWeight, sumBy, positive]
  | cons s xs ih =>
    obtain ⟨hstep, htail⟩ := h
    have point := derivative_weight_le hstep
    have tail := ih (s.rightPositive i) htail
    change weight i (s.order i) s.charge + totalWeight i xs -
        (weight (i+1) (s.order (i+1)) s.charge + totalWeight (i+1) xs) ≤
        1 - positive left
    unfold jump at point
    omega

/-- Summation over the d derivative rows; each row costs exactly one at infinity. -/
theorem face_bound (d : Nat) (xs : List Site)
    (h : ∀ i, i < d → ValidRow i false xs) :
    totalWeight 0 xs ≤ (d : Int) + totalWeight d xs := by
  induction d with
  | zero => simp
  | succ k ih =>
    have earlier := ih (fun i hi => h i (by omega))
    have last := row_bound k xs false (h k (by omega))
    simp [positive] at last
    omega

private theorem pair_sum_nonpos {α : Type} (f g : α → Int) (xs : List α)
    (h : ∀ x ∈ xs, f x + g x ≤ 0) : sumBy f xs + sumBy g xs ≤ 0 := by
  induction xs with
  | nil => simp [sumBy]
  | cons s xs ih =>
    have head := h s (by simp)
    have tail := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    change f s + sumBy f xs + (g s + sumBy g xs) ≤ 0
    omega

/--
Finite recursion from terminating-site information to the ray inequality (R1).

* `nodes p` lists all real sites of the input chart for packet p.
* `rows` contains derivative-order identities, the terminal signed bound,
  and signs along the line; it says nothing about the final ray estimate.
* `capacity` records the input root count on a child disk.
* `separates` identifies a real input child of multiplicity >d with a
  strictly smaller packet and transports its actual projected charge and
  real sheet count. No bound on these child counts is assumed.

The total charge of a packet is its zeroth weight: exactly the sum of the
charges over the real roots of the projected polynomial.
-/
theorem ray_bound {Packet : Type} (d : Nat) (nodes : Packet → List Site)
    (height : Packet → Nat)
    (rows : ∀ p i, i < d → ValidRow i false (nodes p))
    (capacity : ∀ p s, s ∈ nodes p → s.realSheets ≤ s.order d)
    (separates : ∀ p s, s ∈ nodes p → d < s.order d →
      ∃ q, height q < height p ∧ s.charge = totalWeight 0 (nodes q) ∧
        (s.realSheets : Int) = realCount (nodes q))
    (p : Packet) : totalWeight 0 (nodes p) ≤ (d : Int) - realCount (nodes p) := by
  have bounded : ∀ fuel p, height p < fuel →
      totalWeight 0 (nodes p) ≤ (d : Int) - realCount (nodes p) := by
    intro fuel
    induction fuel with
    | zero =>
      intro q hq
      omega
    | succ k ih =>
      intro q hq
      have face := face_bound d (nodes q) (rows q)
      have perSite : ∀ s ∈ nodes q, weight d (s.order d) s.charge + (s.realSheets : Int) ≤ 0 := by
        intro s hs
        have cap := capacity q s hs
        by_cases small : s.order d ≤ d
        · by_cases hz : s.order d = 0
          · have sheetZero : s.realSheets = 0 := by omega
            simp [weight, hz, sheetZero]
          · simp [weight, hz, small]
            <;> omega
        · obtain ⟨child, shorter, chargeEq, sheetsEq⟩ := separates q s hs (by omega)
          have childBound := ih child (by omega)
          have hn : s.order d ≠ 0 := by omega
          simp [weight, hn, small]
          <;> omega
      have remaining := pair_sum_nonpos
        (fun s : Site => weight d (s.order d) s.charge)
        (fun s : Site => (s.realSheets : Int)) (nodes q) perSite
      change totalWeight d (nodes q) + realCount (nodes q) ≤ 0 at remaining
      omega
  exact bounded (height p + 1) p (by omega)

end MixedLoewner.Ray
