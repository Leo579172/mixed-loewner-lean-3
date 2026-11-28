import Std

/-! The two finite sign-counting arguments used when (F1) has a nonprimitive
first comparison. The analytic zero-count and monotonicity inputs have
been separated from the finite alternating-sign calculation. -/
namespace MixedLoewner.FirstComparison

def contribution (rightH sideY : Bool) : Int := if rightH = sideY then 1 else -1
def change (before after : Bool) : Int := if before = after then 0 else 1
def matchCost (a b : Bool) : Int := if a=b then 1 else 0

private theorem maxContribution (h y : Bool) : contribution h y ≤ 1 := by
  cases h <;> cases y <;> decide
private theorem maxMatches (a b : Bool) : matchCost a b ≤ 1 := by
  cases a <;> cases b <;> decide
private theorem complementaryMatches (a b : Bool) : matchCost a b + matchCost a (!b) = 1 := by
  cases a <;> cases b <;> decide
private theorem maxPair (h y y' : Bool) :
    contribution h y + contribution (!h) y' ≤ 2 * change y y' := by
  cases h <;> cases y <;> cases y' <;> decide

/-- A nonempty run of real sign-changing projected zeros. The right sign
of H alternates; the recorded variation counts changes of companion sign. -/
inductive Run (firstH firstY : Bool) : Bool → Bool → Int → Int → Prop
  | single : Run firstH firstY firstH firstY (contribution firstH firstY) 0
  | snoc {h y D v} (tail : Run firstH firstY h y D v) (y' : Bool) :
      Run firstH firstY (!h) y' (D+contribution (!h) y') (v+change y y')

theorem run_charge {a b h y : Bool} {D v : Int} (run : Run a b h y D v) :
    2*D ≤ contribution a b + contribution h y + 2*v := by
  induction run with
  | single => omega
  | @snoc h y D v _ y' ih => have := maxPair h y y'; omega

/-- When F1 is dominated by Q, Rouché bounds sign variation by its degree,
including the possible final sign change up to the right exterior.
Extremal charge forces equality of the exterior signs. -/
theorem dominantComparison {a b h y ext : Bool} {D v : Int} {degree : Nat}
    (run : Run a b h y D v) (variation : v+change y ext ≤ (degree:Int)) :
    D ≤ (degree:Int)+1 ∧ (D = (degree:Int)+1 → h=ext) := by
  have hsum := run_charge run
  have hab := maxContribution a b
  have hhy := maxContribution h y
  have hv : 0 ≤ change y ext := by cases y <;> cases ext <;> decide
  constructor
  · omega
  · intro he
    have last : contribution h y = 1 := by omega
    have tail : change y ext = 0 := by omega
    cases h <;> cases y <;> cases ext <;> simp_all [contribution,change]

def charge (left : Bool) : List Bool → Int
  | [] => 0
  | y :: ys => contribution (!left) y + charge (!left) ys

def endSign (left : Bool) : List Bool → Bool
  | [] => left
  | _ :: ys => endSign (!left) ys

/-- On an interval of sign eta of Z'−aH, positivity of a makes Z monotone
across each gap where H has sign eta. Such a gap cannot have two adverse
endpoints. This is exactly the local information used below. -/
def pairRule (η left : Bool) : List Bool → Prop
  | y :: z :: ys =>
    ((!left) = η → contribution (!left) y + contribution left z ≤ 0) ∧
      pairRule η (!left) (z::ys)
  | _ => True

private theorem tailRule (η left y : Bool) (ys : List Bool) :
    pairRule η left (y::ys) → pairRule η (!left) ys := by
  cases ys with
  | nil => simp [pairRule]
  | cons z zs => exact fun h => h.2

/-- Within one constant-sign interval, possible excess is paid by its
two exterior H signs. The recursion pairs the first two crossings if the
intervening H sign is eta, and otherwise removes one crossing. -/
theorem interval_charge (η left : Bool) (ys : List Bool) (law : pairRule η left ys) :
    charge left ys ≤ matchCost left η + matchCost (endSign left ys) η := by
  match ys with
  | [] => cases η <;> cases left <;> decide
  | [y] => cases η <;> cases left <;> cases y <;> decide
  | y::z::rest =>
    by_cases h : (!left)=η
    · have hp := law.1 h
      have hr := tailRule η (!left) z rest law.2
      simp only [Bool.not_not] at hr
      have ih := interval_charge η left rest hr
      simp only [charge,endSign,Bool.not_not]
      omega
    · have ih := interval_charge η (!left) (z::rest) law.2
      have hy := maxContribution (!left) y
      have hl : matchCost left η = 1 ∧ matchCost (!left) η = 0 := by
        cases left <;> cases η <;> simp_all [matchCost]
      change contribution (!left) y + charge (!left) (z::rest) ≤
        matchCost left η + matchCost (endSign (!left) (z::rest)) η
      omega
termination_by ys.length

/-- A subdivision of the real axis by sign changes of Z'−aH.  The sign
eta flips at each interior cut, and H has the same sign on both sides of
that cut. The initial and terminal H/eta signs are retained. -/
inductive Pieces (initialH initialEta : Bool) : Bool → Bool → Int → Nat → Prop
  | one (ys : List Bool) (law : pairRule initialEta initialH ys) :
      Pieces initialH initialEta (endSign initialH ys) initialEta (charge initialH ys) 0
  | append {h η D cuts} (before : Pieces initialH initialEta h η D cuts)
      (ys : List Bool) (law : pairRule (!η) h ys) :
      Pieces initialH initialEta (endSign h ys) (!η) (D+charge h ys) (cuts+1)

theorem pieces_charge {a b h η : Bool} {D : Int} {cuts : Nat}
    (parts : Pieces a b h η D cuts) :
    D ≤ (cuts:Int) + matchCost a b + matchCost h η := by
  induction parts with
  | one ys law => simpa using interval_charge _ _ _ law
  | @append h η D cuts _ ys law ih =>
    have hf := complementaryMatches h η
    have hi := interval_charge _ _ _ law
    omega

/-- In the tied case of F1 with nonconstant Q, Rouché bounds the number
of cuts by degree(Q)-1. The right exterior sign of the derivative residual
is the leading sign of Q. -/
theorem tiedComparison {a b h η : Bool} {D : Int} {cuts degree : Nat}
    (parts : Pieces a b h η D cuts) (zeroCount : cuts+1 ≤ degree) :
    D ≤ (degree:Int)+1 ∧ (D = (degree:Int)+1 → h=η) := by
  have hb := pieces_charge parts
  have hx := maxMatches a b
  have hy := maxMatches h η
  constructor
  · omega
  · intro he
    have finalSign : matchCost h η = 1 := by omega
    cases h <;> cases η <;> simp_all [matchCost]

end MixedLoewner.FirstComparison
