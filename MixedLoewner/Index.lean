import Std

/-!
# From ray estimates to the index

This file proves the finite arithmetic part of the winding calculation. A
`Ray` records counts on an oriented transverse slice. A `Tangent` pairs
the two orientations of one projective tangent line. The definitions specify
the information that the analytic proof must supply, without asserting that
an arbitrary analytic germ supplies it.

All count inequalities are stated after embedding the natural counts in the
integers. This permits signed winding corrections. In particular the primary
global theorem uses twice the number of branches and has no parity hypothesis.
-/

namespace MixedLoewner.Index

structure Ray where
  realInput : Nat
  upperOutput : Nat
  lowerOutput : Nat
deriving Repr

def Ray.discrepancy (r : Ray) : Int :=
  (r.lowerOutput : Int) - (r.upperOutput : Int)

/-- The local Rouché mass at a tangent of multiplicity `m > d`. -/
def Ray.hasOutputMass (r : Ray) (m d : Nat) : Prop :=
  (r.lowerOutput : Int) + (r.upperOutput : Int) = (m : Int) - (d : Int)

/-- The analytic estimate (R1), expressed in the lower-minus-upper convention. -/
def Ray.signedBound (r : Ray) (d : Nat) : Prop :=
  r.discrepancy ≤ (d : Int) - (r.realInput : Int)

/-- The signed bound is exactly the bound on twice the lower root count. -/
theorem lower_count_iff (r : Ray) (m d : Nat) (mass : r.hasOutputMass m d) :
    r.signedBound d ↔ 2 * (r.lowerOutput : Int) ≤ (m : Int) - (r.realInput : Int) := by
  unfold Ray.signedBound Ray.discrepancy
  unfold Ray.hasOutputMass at mass
  omega

/-- When the remaining input roots form `pairs` conjugate pairs, each lower
output root is covered by the allowance of one pair. -/
theorem lower_count_le_pairs_iff (r : Ray) (m d pairs : Nat)
    (mass : r.hasOutputMass m d)
    (inputMass : (m : Int) = (r.realInput : Int) + 2 * (pairs : Int)) :
    r.signedBound d ↔ r.lowerOutput ≤ pairs := by
  rw [lower_count_iff r m d mass]
  omega

/-- The two copies of the oriented argument-principle identity (I4) both use
the upper half-plane. In terms of the output mass, (I4) is an exact equality. -/
theorem twice_upper_eq (r : Ray) (m d : Nat) (mass : r.hasOutputMass m d) :
    2 * (r.upperOutput : Int) = (m : Int) - (d : Int) - r.discrepancy := by
  unfold Ray.discrepancy
  unfold Ray.hasOutputMass at mass
  omega

structure Tangent where
  multiplicity : Nat
  positive : Ray
  negative : Ray
deriving Repr

def Tangent.realMass (t : Tangent) : Int :=
  (t.positive.realInput : Int) + (t.negative.realInput : Int)

def Tangent.upperMass (t : Tangent) : Int :=
  (t.positive.upperOutput : Int) + (t.negative.upperOutput : Int)

/-- The summand in the displaced homogeneous winding bound (I3). -/
def Tangent.boundaryCredit (t : Tangent) (d : Nat) : Int :=
  if t.multiplicity ≤ d then (t.multiplicity : Int)
  else 2 * (d : Int) - (t.multiplicity : Int)

/-- For a low tangent only the bound on real input sheets is used.
For a high tangent both the output mass and the signed local estimate are used. -/
def Tangent.localBounds (t : Tangent) (d : Nat) : Prop :=
  if t.multiplicity ≤ d then
    t.positive.realInput ≤ t.multiplicity ∧ t.negative.realInput ≤ t.multiplicity
  else
    (t.positive.hasOutputMass t.multiplicity d ∧ t.positive.signedBound d) ∧
    (t.negative.hasOutputMass t.multiplicity d ∧ t.negative.signedBound d)

/-- At a high tangent, the two ray contributions cancel the leading dependence
on its multiplicity. This is the per-line identity in the global assembly. -/
theorem high_tangent_balance (t : Tangent) (d : Nat) (high : ¬ t.multiplicity ≤ d)
    (hp : t.positive.hasOutputMass t.multiplicity d)
    (hn : t.negative.hasOutputMass t.multiplicity d) :
    2 * (t.boundaryCredit d + t.upperMass) =
      2 * (d : Int) - t.positive.discrepancy - t.negative.discrepancy := by
  have p := twice_upper_eq t.positive t.multiplicity d hp
  have n := twice_upper_eq t.negative t.multiplicity d hn
  simp only [Tangent.boundaryCredit, if_neg high, Tangent.upperMass]
  omega

theorem tangent_credit_bound (t : Tangent) (d : Nat) (h : t.localBounds d) :
    t.realMass ≤ 2 * (t.boundaryCredit d + t.upperMass) := by
  by_cases hlow : t.multiplicity ≤ d
  · simp only [Tangent.localBounds, if_pos hlow] at h
    obtain ⟨hp, hn⟩ := h
    simp only [Tangent.realMass, Tangent.boundaryCredit, if_pos hlow, Tangent.upperMass]
    omega
  · simp only [Tangent.localBounds, if_neg hlow] at h
    obtain ⟨⟨pm, pb⟩, ⟨nm, nb⟩⟩ := h
    rw [high_tangent_balance t d hlow pm nm]
    unfold Ray.signedBound at pb nb
    unfold Tangent.realMass
    omega

/-- A finite sum on the actual list of projective tangent lines. -/
def tangentSum (weight : Tangent → Int) : List Tangent → Int
  | [] => 0
  | t :: ts => weight t + tangentSum weight ts

theorem finite_tangent_credit_bound (ts : List Tangent) (d : Nat)
    (h : ∀ t ∈ ts, t.localBounds d) :
    tangentSum Tangent.realMass ts ≤
      2 * (tangentSum (fun t => t.boundaryCredit d) ts +
        tangentSum Tangent.upperMass ts) := by
  induction ts with
  | nil => simp [tangentSum]
  | cons t ts ih =>
    have here := tangent_credit_bound t d (h t (by simp))
    have rest := ih (fun u hu => h u (by simp [hu]))
    simp only [tangentSum]
    omega

/-- The analytic inputs are (I3), the exact index decomposition (I1), and the
local counts on each real input tangent. Upper roots at any other direction
are allowed through the arbitrary nonnegative count `extraUpper`. -/
theorem global_doubled_branch_bound (ts : List Tangent) (d extraUpper : Nat)
    (displacedWinding index : Int)
    (localInfo : ∀ t ∈ ts, t.localBounds d)
    (homogeneous : -(d : Int) + tangentSum (fun t => t.boundaryCredit d) ts
      ≤ displacedWinding)
    (argumentPrinciple : index =
      displacedWinding + tangentSum Tangent.upperMass ts + (extraUpper : Int)) :
    tangentSum Tangent.realMass ts - 2 * (d : Int) ≤ 2 * index := by
  have h := finite_tangent_credit_bound ts d localInfo
  omega

/-- If the sum of the two oriented half-branch counts is twice `b`, this gives
the manuscript's strengthened bound. -/
theorem global_branch_bound (ts : List Tangent) (d extraUpper b : Nat)
    (displacedWinding index : Int)
    (localInfo : ∀ t ∈ ts, t.localBounds d)
    (homogeneous : -(d : Int) + tangentSum (fun t => t.boundaryCredit d) ts
      ≤ displacedWinding)
    (argumentPrinciple : index =
      displacedWinding + tangentSum Tangent.upperMass ts + (extraUpper : Int))
    (branches : tangentSum Tangent.realMass ts = 2 * (b : Int)) :
    (b : Int) - (d : Int) ≤ index := by
  have h := global_doubled_branch_bound ts d extraUpper displacedWinding index
    localInfo homogeneous argumentPrinciple
  omega

/-- The alternatives for a nonzero complex linear factor on the displaced
angular contour. Their geometric interpretation is an analytic input. -/
inductive LinearTurn where
  | positive
  | negative
deriving Repr

def LinearTurn.winding : LinearTurn → Int
  | .positive => 1
  | .negative => -1

def windingSum : List LinearTurn → Int
  | [] => 0
  | turn :: tail => turn.winding + windingSum tail

theorem linear_turns_bound (turns : List LinearTurn) :
    -(turns.length : Int) ≤ windingSum turns := by
  induction turns with
  | nil => simp [windingSum]
  | cons turn tail ih =>
    cases turn <;> simp [windingSum, LinearTurn.winding] <;> omega

/-- The leading output has `M-d` linear factors and any angular upper roots add
a nonnegative correction. This proves the low-degree bound from those inputs. -/
theorem degree_lower_bound (turns : List LinearTurn) (M d upperCount : Nat)
    (index : Int) (degree : (turns.length : Int) = (M : Int) - (d : Int))
    (argumentPrinciple : index = windingSum turns + (upperCount : Int)) :
    -((M : Int) - (d : Int)) ≤ index := by
  have h := linear_turns_bound turns
  omega

/-- Combining the high-degree branch bound with the low-degree output estimate
has no missing range of effective degrees. -/
theorem all_degrees_ordinary_bound (M d b : Nat) (index : Int)
    (high : 2 * (d : Int) - 1 ≤ (M : Int) → (b : Int) - (d : Int) ≤ index)
    (low : (M : Int) < 2 * (d : Int) - 1 → -((M : Int) - (d : Int)) ≤ index) :
    -(d : Int) ≤ index := by
  by_cases h : 2 * (d : Int) - 1 ≤ (M : Int)
  · have hh := high h
    omega
  · have hlt : (M : Int) < 2 * (d : Int) - 1 := by omega
    have hl := low hlt
    omega

/-- The last sign change for a real input, once the analytic conjugation
identity for winding is provided. -/
theorem conjugate_index_bound (d : Nat) (index conjugateIndex : Int)
    (mixed : -(d : Int) ≤ index) (conjugation : conjugateIndex = -index) :
    conjugateIndex ≤ (d : Int) := by
  omega

end MixedLoewner.Index
