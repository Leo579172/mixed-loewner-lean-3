import Std

/-!
# Signed local comparison

For a real polynomial at a real point, record its order of vanishing and
the sign of its first nonzero Taylor coefficient (true means positive).
This module proves the order/sign part of inequalities (2) and (3) from
Section 5 of the manuscript. The hypotheses describing a derivative or a
child packet are stated explicitly. They do not assert the conclusion.
-/

namespace MixedLoewner.Drift

/-- Half the change of sign of the product of two real germs, in terms of
their orders and their signs on the right. -/
def productJump (a b : Nat) (sa sb : Bool) : Int :=
  if (a + b) % 2 = 1 then (if sa = sb then 1 else -1) else 0

/-- Right side of (1) for mass `m`, rank `k` and the two right signs. -/
def signedCap (m k : Nat) (gamma witness : Bool) : Int :=
  (k : Int) + productJump m k gamma witness

theorem jump_lower (a b : Nat) (sa sb : Bool) : -1 ≤ productJump a b sa sb := by
  by_cases hp : (a + b) % 2 = 1 <;> by_cases hs : sa = sb <;> simp [productJump, hp, hs]

theorem jump_upper (a b : Nat) (sa sb : Bool) : productJump a b sa sb ≤ 1 := by
  by_cases hp : (a + b) % 2 = 1 <;> by_cases hs : sa = sb <;> simp [productJump, hp, hs]

/-- A positive primitive with zero integration constant has product
jump +1 with its derivative, including at a multiple zero. -/
theorem primitive_jump (r : Nat) (s : Bool) : productJump (r+1) r s s = 1 := by
  have hp : (r+1+r) % 2 = 1 := by omega
  simp [productJump, hp]

theorem primitive_jump_right (r : Nat) (s : Bool) : productJump r (r+1) s s = 1 := by
  have hp : (r+(r+1)) % 2 = 1 := by omega
  simp [productJump, hp]

private theorem vanishing_cost (r : Nat) (sc sr : Bool) :
    0 ≤ (r : Int) + productJump 0 r sc sr := by
  by_cases hz : r = 0
  · simp [hz, productJump]
  · have h := jump_lower 0 r sc sr
    omega

private theorem opposite_jumps (c : Nat) (sa sc sr : Bool) (h : sa ≠ sr) :
    productJump 0 c sa sc + productJump c 0 sc sr = 0 := by
  by_cases hp : c % 2 = 1
  · cases sa <;> cases sc <;> cases sr <;> simp_all [productJump]
  · simp [productJump, hp]

private theorem simple_drift_cost (c : Nat) (sa sc sr : Bool) :
    0 ≤ productJump 0 c sa sc + 1 + productJump c 1 sc sr := by
  by_cases hp : c % 2 = 1
  · have hq : (c + 1) % 2 ≠ 1 := by omega
    have hz : productJump c 1 sc sr = 0 := by simp [productJump, hq]
    have hb := jump_lower 0 c sa sc
    omega
  · have hz : productJump 0 c sa sc = 0 := by simp [productJump, hp]
    have hb := jump_lower c 1 sc sr
    omega

inductive SiteKind where
  | common
  | privateZero
  | outside
  deriving DecidableEq

/-- The local weight in (2). -/
def weight (site : SiteKind) (D : Int) (k : Nat) : Int :=
  match site with
  | .common => D - (k : Int)
  | .privateZero => -1
  | .outside => 0

/--
The pointwise drift bound (3). Write `A=C_k` and `C'=αA+R` with `α≥0` and
nonzero drift `R`. The three orders `a,c,r` and signs `sa,sc,sr` refer to
`A,C,R`; `m` is the order of the projected polynomial. `hDerivative`
is precisely the leading Taylor term rule when `R` dominates or the
leading signs agree. `hExit` and `hChild` are the smaller-packet estimates
(1) at their two possible transmitted ranks. No upper bound on the degree,
rank, or number of real sites is needed for this local lemma.
-/
theorem pointwiseDrift
    (site : SiteKind) (k m a c r : Nat) (D : Int) (sa sc sr : Bool)
    (hk : 1 ≤ k) (hSize : D ≤ (m : Int))
    (hOrder : match site with
      | .common => a = m + k
      | .privateZero => 0 < a
      | .outside => a = 0)
    (hDerivative : 0 < c → (r < a ∨ (r = a ∧ sr = sa)) →
      c = r + 1 ∧ sc = sr)
    (hExit : site = .common → c = 0 → D ≤ signedCap m k sa sc)
    (hChild : site = .common → 0 < c → r < a →
      D ≤ signedCap m (k+r+1) sa sr) :
    weight site D k ≤ productJump a c sa sc + (r : Int) + productJump c r sc sr := by
  cases site with
  | common =>
    change a = m + k at hOrder
    subst a
    change D - (k : Int) ≤ _
    by_cases hz : c = 0
    · subst c
      have h := hExit rfl rfl
      unfold signedCap at h
      have heq : productJump (m+k) 0 sa sc = productJump m k sa sc := by
        simp [productJump]
      have hcost := vanishing_cost r sc sr
      omega
    · have hc : 0 < c := by omega
      by_cases hr : r < m+k
      · obtain ⟨hco, hsg⟩ := hDerivative hc (Or.inl hr)
        have hb := hChild rfl hc hr
        subst c
        subst sc
        have hOne := primitive_jump r sr
        have heq : productJump (m+k) (r+1) sa sr =
            productJump m (k+r+1) sa sr := by
          simp [productJump, Nat.add_assoc]
        unfold signedCap at hb
        omega
      · have h1 := jump_lower (m+k) c sa sc
        have h2 := jump_lower c r sc sr
        omega
  | privateZero =>
    change 0 < a at hOrder
    change -1 ≤ _
    have h1 := jump_lower a c sa sc
    by_cases hr : r = 0
    · subst r
      by_cases hc : c = 0
      · subst c
        simpa [productJump] using h1
      · have hpos : 0 < c := by omega
        obtain ⟨hco, hsg⟩ := hDerivative hpos (Or.inl hOrder)
        subst c
        subst sc
        have h2 := primitive_jump 0 sr
        omega
    · have h2 := jump_lower c r sc sr
      omega
  | outside =>
    change a = 0 at hOrder
    subst a
    change 0 ≤ _
    by_cases hc : c = 0
    · subst c
      have hcost := vanishing_cost r sc sr
      simpa [productJump] using hcost
    · have hpos : 0 < c := by omega
      by_cases hr : r = 0
      · subst r
        by_cases hs : sa = sr
        · subst sa
          obtain ⟨hco, hsg⟩ := hDerivative hpos (Or.inr ⟨rfl, rfl⟩)
          subst c
          subst sc
          simp [productJump]
        · have h0 := opposite_jumps c sa sc sr hs
          omega
      · by_cases hsimple : r = 1
        · subst r
          exact simple_drift_cost c sa sc sr
        · have h1 := jump_lower 0 c sa sc
          have h2 := jump_lower c r sc sr
          omega


/-- After adjoining a new primitive, a zero is common exactly when it was
already common and the new primitive vanishes there. -/
def nextKind (site : SiteKind) (c : Nat) : SiteKind :=
  if c = 0 then .outside else
  match site with
  | .common => .common
  | _ => .privateZero

/-- Pointwise telescoping inequality in the passage from k to k+1 true
primitives. The primitive rule expresses the first Taylor term of C'=αA
at a zero of C, with α strictly positive. -/
theorem pureTransition
    (site : SiteKind) (k m a c : Nat) (D : Int) (sa sc : Bool)
    (hOrder : match site with
      | .common => a = m+k
      | .privateZero => 0 < a
      | .outside => a = 0)
    (hPrimitive : 0 < c → c = a+1 ∧ sc = sa)
    (hExit : site = .common → c = 0 → D ≤ signedCap m k sa sc) :
    weight site D k ≤ productJump a c sa sc + weight (nextKind site c) D (k+1) := by
  by_cases hz : c = 0
  · subst c
    cases site with
    | common =>
      change a = m+k at hOrder
      subst a
      have hb := hExit rfl rfl
      simp [weight, nextKind, productJump, signedCap] at hb ⊢
      omega
    | privateZero =>
      simpa [weight, nextKind] using jump_lower a 0 sa sc
    | outside =>
      change a = 0 at hOrder
      simp [weight, nextKind, hOrder, productJump]
  · obtain ⟨hc, hs⟩ := hPrimitive (by omega)
    subst c
    subst sc
    have hj := primitive_jump_right a sa
    cases site <;> simp [weight, nextKind, hj] <;> omega

/-- Finite accumulation version of (3). The three sums are kept
separate so that exterior-jump and degree bounds can be applied to them. -/
theorem sumPointwise {α : Type} (points : List α) (u ac cost cr : α → Int)
    (h : ∀ z ∈ points, u z ≤ ac z + cost z + cr z) :
    (points.map u).sum ≤ (points.map ac).sum + (points.map cost).sum + (points.map cr).sum := by
  induction points with
  | nil => simp
  | cons z rest ih =>
    have hz := h z (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons]
    omega

end MixedLoewner.Drift
