import MixedLoewner.Drift
import MixedLoewner.Ray
import MixedLoewner.FirstComparison

/-!
# The simultaneous signed-packet induction

A comparison chart records Taylor orders, right signs, exterior jumps and
the child ranks supplied by transport. Its constructors contain no assumptions
of signed bounds on children. The theorem derives every child estimate by
strong induction on the number of *distinct odd real arcs*.
-/

namespace MixedLoewner.SignedInduction

open MixedLoewner.Drift

structure Packet where
  arcs : Nat
  charge : Int
  rightSign : Bool
  sizeBound : charge ≤ (arcs : Int)
  parity : charge % 2 = (arcs : Int) % 2

structure Site where
  child : Packet
  mass : Nat
  sizeBound : child.arcs ≤ mass
  parity : mass % 2 = child.arcs % 2

structure Jet where
  ord : Nat
  sg : Bool

structure Row where
  kind : Site → SiteKind
  jet : Site → Jet

def Row.contribution (row : Row) (k : Nat) (s : Site) : Int :=
  weight (row.kind s) s.child.charge k

def jump (A C : Jet) := productJump A.ord C.ord A.sg C.sg

def constantJet (sign : Bool) : Jet := ⟨0, sign⟩

/-- The order and sign at a common zero follow from k positive primitives.
Private zeros and regular points only need their vanishing/nonvanishing. -/
structure RowConditions (sites : List Site) (k : Nat) (row : Row) : Prop where
  orderAt : ∀ s ∈ sites, match row.kind s with
    | .common => (row.jet s).ord = s.mass+k
    | .privateZero => 0 < (row.jet s).ord
    | .outside => (row.jet s).ord = 0
  commonSign : ∀ s ∈ sites, row.kind s = .common → (row.jet s).sg = s.child.rightSign

abbrev Assigned := Packet → Nat → Bool → Prop

private theorem cap_mass (s : Site) (k : Nat) (γ : Bool) :
    signedCap s.mass k s.child.rightSign γ = signedCap s.child.arcs k s.child.rightSign γ := by
  have hp := s.parity
  have hh : (s.mass+k)%2 = (s.child.arcs+k)%2 := by omega
  simp [signedCap,productJump,hh]

/-- A plain bound by the rank satisfies the signed bound by parity. -/
theorem cap_of_charge_le (p : Packet) (k : Nat) (s : Bool) (h : p.charge ≤ (k:Int)) :
    p.charge ≤ signedCap p.arcs k p.rightSign s := by
  have hp := p.parity
  unfold signedCap productJump
  split
  · split <;> omega
  · omega

/-- A bound at a smaller rank is sufficient; at the same rank its sign
must agree with the final sign. -/
theorem relax_rank (p : Packet) (j L : Nat) (s t : Bool)
    (hj : j ≤ L) (hs : j = L → s = t)
    (hb : p.charge ≤ signedCap p.arcs j p.rightSign s) :
    p.charge ≤ signedCap p.arcs L p.rightSign t := by
  by_cases he : j = L
  · simpa [he, hs he] using hb
  · apply cap_of_charge_le
    have hu := jump_upper p.arcs j p.rightSign s
    unfold signedCap at hb
    omega

private theorem firstExit (p : Packet) (L : Nat) (w : Bool)
    (hl : p.charge ≤ (L:Int)+1)
    (hsg : p.charge = (L:Int)+1 → p.rightSign = w) :
    p.charge ≤ signedCap p.arcs L p.rightSign w := by
  by_cases h : p.charge ≤ (L:Int)
  · exact cap_of_charge_le p L w h
  · have he : p.charge = (L:Int)+1 := by omega
    have hp := p.parity
    have hn : (p.arcs+L)%2=1 := by omega
    simp [signedCap,productJump,hn,hsg he,he]

private theorem sumTwo {α : Type} (xs : List α) (f g h : α → Int)
    (localBound : ∀ x ∈ xs, f x ≤ g x + h x) :
    (xs.map f).sum ≤ (xs.map g).sum + (xs.map h).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := localBound x (by simp)
    have ht := ih (fun y hy => localBound y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem sumOne {α : Type} (xs : List α) (f g : α → Int)
    (localBound : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := localBound x (by simp)
    have ht := ih (fun y hy => localBound y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons]
    omega

/-- Three possible outcomes at cutoff k. A pure primitive advances the
cutoff, while a constant stop and a nonzero drift end the current chart.
In the terminal case k=L the old assignment is retained on proper children.
A new nonzero constant may terminate a smaller cutoff with another sign. -/
inductive Chain (assigned : Assigned) (p : Packet) (L : Nat) (w : Bool)
    (sites : List Site) (rows : Nat → Row) : Nat → Prop where
  | stop (k : Nat) (t : Bool) (leRank : k ≤ L) (same : k = L → t=w)
      (conditions : RowConditions sites k (rows k))
      (grants : ∀ s ∈ sites, (rows k).kind s = .common → k < s.child.arcs →
        assigned s.child k t)
      (exterior : (sites.map (fun s => jump ((rows k).jet s) (constantJet t))).sum =
        productJump p.arcs k p.rightSign t) : Chain assigned p L w sites rows k
  | pure (k : Nat)
      (conditions : RowConditions sites k (rows k))
      (nextKindAt : ∀ s ∈ sites, (rows (k+1)).kind s =
        nextKind ((rows k).kind s) ((rows (k+1)).jet s).ord)
      (leading : ∀ s ∈ sites, 0 < ((rows (k+1)).jet s).ord →
        ((rows (k+1)).jet s).ord = ((rows k).jet s).ord+1 ∧
        ((rows (k+1)).jet s).sg = ((rows k).jet s).sg)
      (grants : ∀ s ∈ sites, (rows k).kind s = .common →
        ((rows (k+1)).jet s).ord=0 → k < s.child.arcs →
        assigned s.child k ((rows (k+1)).jet s).sg)
      (exterior : (sites.map (fun s => jump ((rows k).jet s) ((rows (k+1)).jet s))).sum = 1)
      (next : Chain assigned p L w sites rows (k+1)) : Chain assigned p L w sites rows k
  | drift (k rmax : Nat) (C R : Site → Jet) (rsign : Bool)
      (leRank : k+rmax+1 ≤ L) (same : k+rmax+1=L → rsign=w)
      (conditions : RowConditions sites k (rows k))
      (leading : ∀ s ∈ sites, 0 < (C s).ord →
        ((R s).ord < ((rows k).jet s).ord ∨
          ((R s).ord = ((rows k).jet s).ord ∧ (R s).sg = ((rows k).jet s).sg)) →
        (C s).ord = (R s).ord+1 ∧ (C s).sg = (R s).sg)
      (exits : ∀ s ∈ sites, (rows k).kind s = .common → (C s).ord=0 →
        k < s.child.arcs → assigned s.child k (C s).sg)
      (child : ∀ s ∈ sites, (rows k).kind s = .common → 0 < (C s).ord →
        (R s).ord < ((rows k).jet s).ord → k+(R s).ord+1 < s.child.arcs →
        assigned s.child (k+(R s).ord+1) (R s).sg)
      (budget : (sites.map (fun s => ((R s).ord : Int))).sum ≤ (rmax : Int))
      (exterior :
        (sites.map (fun s => jump ((rows k).jet s) (C s))).sum +
        (sites.map (fun s => jump (C s) (R s))).sum =
        1 + productJump p.arcs (k+rmax+1) p.rightSign rsign) : Chain assigned p L w sites rows k

/-- Data at the first genuine separation: either the nonprimitive first
comparison or the first positive primitive and a sequence of chart comparisons. -/
inductive Split (assigned : Assigned) (p : Packet) (L : Nat) (w : Bool) : Prop where
  | dominated (firstH firstY lastY ext : Bool) (v : Int) (degree : Nat)
      (degreeBound : degree ≤ L) (leadingSign : degree=L → ext=w)
      (run : FirstComparison.Run firstH firstY p.rightSign lastY p.charge v)
      (variations : v + FirstComparison.change lastY ext ≤ (degree:Int))
  | tied (firstH firstEta lastEta : Bool) (cuts degree : Nat)
      (degreeBound : degree ≤ L) (leadingSign : degree=L → lastEta=w)
      (pieces : FirstComparison.Pieces firstH firstEta p.rightSign lastEta p.charge cuts)
      (zeroCount : cuts+1 ≤ degree)
  /-- A continuous-argument or analytic zero-count proof can establish the
  first degree bound directly on the measured packet. -/
  | measured (degree : Nat) (sign : Bool) (degreeBound : degree ≤ L)
      (leadingSign : degree=L → sign=w) (degreeExit : p.charge ≤ (degree:Int)+1)
      (equalitySign : p.charge=(degree:Int)+1 → p.rightSign=sign)
  | primitive (sites : List Site) (rows : Nat → Row)
      (smaller : ∀ s ∈ sites, s.child.arcs < p.arcs)
      (first : p.charge ≤ 1 + (sites.map ((rows 1).contribution 1)).sum)
      (chain : Chain assigned p L w sites rows 1)

private def SmallerBounds (a : Assigned) (p : Packet) : Prop :=
  ∀ q : Packet, q.arcs < p.arcs → ∀ k t, 0 < k → a q k t →
    q.charge ≤ signedCap q.arcs k q.rightSign t

private theorem childBound
    {assigned : Assigned} {p : Packet} {s : Site} (ih : SmallerBounds assigned p)
    (hs : s.child.arcs < p.arcs) (k : Nat) (t : Bool) (hk : 0 < k)
    (grant : k < s.child.arcs → assigned s.child k t) :
    s.child.charge ≤ signedCap s.mass k s.child.rightSign t := by
  rw [cap_mass]
  by_cases h : k < s.child.arcs
  · exact ih s.child hs k t hk (grant h)
  · apply cap_of_charge_le
    have := s.child.sizeBound
    omega

private theorem executeChain
    {assigned : Assigned} {p : Packet} {L : Nat} {w : Bool}
    {sites : List Site} {rows : Nat → Row} {k : Nat}
    (ih : SmallerBounds assigned p) (smaller : ∀ s ∈ sites, s.child.arcs < p.arcs)
    (chain : Chain assigned p L w sites rows k) :
    0 < k → p.charge ≤ (k:Int) + (sites.map ((rows k).contribution k)).sum →
    p.charge ≤ signedCap p.arcs L p.rightSign w := by
  induction chain with
  | stop k t leRank same conditions grants exterior =>
    intro hk hbase
    apply relax_rank p k L t w leRank same
    have localBound (s : Site) (hs : s ∈ sites) :
        (rows k).contribution k s ≤ jump ((rows k).jet s) (constantJet t) := by
      have horder := conditions.orderAt s hs
      cases hkind : (rows k).kind s with
      | common =>
        simp only [hkind] at horder
        have hc := childBound ih (smaller s hs) k t hk (grants s hs hkind)
        have hsg := conditions.commonSign s hs hkind
        simp [Row.contribution,hkind,weight,jump,constantJet,horder,hsg,productJump,signedCap] at hc ⊢
        omega
      | privateZero =>
        simpa [Row.contribution,hkind,weight,jump,constantJet] using
          (jump_lower ((rows k).jet s).ord 0 ((rows k).jet s).sg t)
      | outside =>
        simp only [hkind] at horder
        simp [Row.contribution,hkind,weight,jump,constantJet,horder,productJump]
    have hs := sumOne sites _ _ localBound
    unfold signedCap
    omega
  | pure k conditions nextKindAt leading grants exterior next rec =>
    intro hk hbase
    apply rec (by omega)
    have hlocal (s : Site) (hs : s ∈ sites) :
        (rows k).contribution k s ≤
        jump ((rows k).jet s) ((rows (k+1)).jet s) +
        (rows (k+1)).contribution (k+1) s := by
      unfold Row.contribution jump
      rw [nextKindAt s hs]
      apply pureTransition _ _ s.mass _ _ _ _ _ (conditions.orderAt s hs) (leading s hs)
      intro hkind hzero
      rw [conditions.commonSign s hs hkind]
      exact childBound ih (smaller s hs) k _ hk (grants s hs hkind hzero)
    have hs := sumTwo sites _ _ _ hlocal
    omega
  | drift k rmax C R rsign leRank same conditions leading exits child budget exterior =>
    intro hk hbase
    apply relax_rank p (k+rmax+1) L rsign w leRank same
    have hlocal (s : Site) (hs : s ∈ sites) :
        (rows k).contribution k s ≤
        jump ((rows k).jet s) (C s) + ((R s).ord:Int) + jump (C s) (R s) := by
      have hsize := s.child.sizeBound
      have hmass := s.sizeBound
      apply pointwiseDrift _ k s.mass _ _ _ _ _ _ _ hk (by omega)
        (conditions.orderAt s hs) (leading s hs)
      · intro hkind hzero
        rw [conditions.commonSign s hs hkind]
        exact childBound ih (smaller s hs) k _ hk (exits s hs hkind hzero)
      · intro hkind hpos hlt
        rw [conditions.commonSign s hs hkind]
        exact childBound ih (smaller s hs) _ _ (by omega) (child s hs hkind hpos hlt)
    have hs := sumPointwise sites _ _ _ _ hlocal
    unfold signedCap
    omega

/-- The abstract conclusion of Section 5. The relation `assigned` records
rank/sign propagation from the characteristic calculation. The only analytic
input here is an actual comparison chart for each nontrivial assigned packet. -/
theorem signedPacketInduction (assigned : Assigned)
    (charts : ∀ p k t, 0 < k → assigned p k t → k < p.arcs → Split assigned p k t)
    (p : Packet) (L : Nat) (w : Bool) (hL : 0 < L) (hAssigned : assigned p L w) :
    p.charge ≤ signedCap p.arcs L p.rightSign w := by
  have all (n : Nat) : ∀ q : Packet, q.arcs = n → ∀ k t, 0 < k → assigned q k t →
      q.charge ≤ signedCap q.arcs k q.rightSign t := by
    induction n using Nat.strongRecOn with
    | ind n rec =>
      intro q hqn k t hk ha
      by_cases hsmall : k < q.arcs
      · cases charts q k t hk ha hsmall with
        | dominated a b lastY ext v degree hd hs run variation =>
          obtain ⟨hb, he⟩ := FirstComparison.dominantComparison run variation
          exact relax_rank q degree k ext t hd hs (firstExit q degree ext hb he)
        | tied a b η cuts degree hd hs parts count =>
          obtain ⟨hb, he⟩ := FirstComparison.tiedComparison parts count
          exact relax_rank q degree k η t hd hs (firstExit q degree η hb he)
        | measured degree sign hd hs bound equality =>
          exact relax_rank q degree k sign t hd hs (firstExit q degree sign bound equality)
        | primitive sites rows smaller first chain =>
          have ih : SmallerBounds assigned q := by
            intro q' hlt j s hj hgrant
            exact rec q'.arcs (by omega) q' rfl j s hj hgrant
          exact executeChain ih smaller chain (by decide) (by simpa using first)
      · apply cap_of_charge_le
        have := q.sizeBound
        omega
  exact all p.arcs p rfl L w hL hAssigned


/-- Handoff from the crossing-packet induction to the signed-exit constructor
in the ray recursion. Here m is the order of the level-i primitive; the
projected site has mass m-i, whose parity is the number of odd arcs. -/
theorem terminalDerivativeStep (assigned : Assigned)
    (charts : ∀ p k t, 0 < k → assigned p k t → k < p.arcs → Split assigned p k t)
    (p : Packet) (i m : Nat) (w : Bool) (hi : 0 < i) (hm : i < m)
    (hParity : (m-i)%2 = p.arcs%2) (grant : assigned p i w) :
    MixedLoewner.Ray.DerivativeStep i p.charge m 0
      (MixedLoewner.Ray.exitJump m (decide (p.rightSign = w))) := by
  apply MixedLoewner.Ray.DerivativeStep.signedExit _ _ hm
  have bound := signedPacketInduction assigned charts p i w hi grant
  have hmod : (p.arcs+i)%2 = m%2 := by omega
  simpa [signedCap, productJump, MixedLoewner.Ray.exitJump,hmod] using bound

end MixedLoewner.SignedInduction
