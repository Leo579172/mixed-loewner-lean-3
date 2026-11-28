import MixedLoewner.SignedInduction
import MixedLoewner.BoundaryAssembly
import MixedLoewner.GermReduction
import MixedLoewner.LocalIndex

/-! Connect the signed packet induction to every positive-rank terminal
step, and the alternating signs calculation to every rank-zero terminal step.
This interface never asks for the signed terminal inequality. -/
namespace MixedLoewner.ChartAssembly
open MixedLoewner

/-- Sum of alternating signed crossings, given the sign of the last crossing
and a common companion sign. Order zero means an empty crossing list. -/
def alternating : Nat → Bool → Bool → Int
  | 0, _, _ => 0
  | n+1, right, witness => alternating n (!right) witness + (if right = witness then 1 else -1)

theorem alternating_eq (n : Nat) (right witness : Bool) :
    alternating n right witness = Ray.exitJump n (decide (right = witness)) := by
  induction n generalizing right with
  | zero => simp [alternating, Ray.exitJump]
  | succ n ih =>
    rw [alternating, ih]
    by_cases h : n%2=1
    · have hn : (n+1)%2 ≠ 1 := by omega
      cases right <;> cases witness <;> simp [Ray.exitJump, h, hn]
    · have hn : (n+1)%2 = 1 := by omega
      cases right <;> cases witness <;> simp [Ray.exitJump, h, hn]

structure Comparisons where
  assigned : SignedInduction.Assigned
  charts : ∀ p k t, 0 < k → assigned p k t → k < p.arcs →
    SignedInduction.Split assigned p k t

/-- The analytic facts needed at an ordered real site. Positive-rank exits
carry a rank/sign assignment. Level-zero exits carry crossing signs. -/
inductive Step (c : Comparisons) : Nat → Int → Nat → Nat → Int → Prop where
  | regular (i : Nat) (charge : Int) : Step c i charge 0 0 0
  | primitive (i m : Nat) (charge : Int) : Step c i charge m (m+1) 1
  | shortExit (i m : Nat) (charge j : Int) (hr : 0 < m) (hs : m ≤ i) (hj : -1 ≤ j) :
      Step c i charge m 0 j
  | alternatingExit (m numArcs : Nat) (right witness : Bool) (hm : 0 < m)
      (parity : numArcs%2 = m%2) :
      Step c 0 (alternating numArcs right witness) m 0
        (Ray.exitJump m (decide (right = witness)))
  | assignedExit (p : SignedInduction.Packet) (i m : Nat) (w : Bool) (hi : 0 < i)
      (hm : i < m) (parity : (m-i)%2 = p.arcs%2) (grant : c.assigned p i w) :
      Step c i p.charge m 0 (Ray.exitJump m (decide (p.rightSign = w)))

theorem Step.toDerivative {c : Comparisons} {i : Nat} {charge : Int} {m n : Nat} {j : Int}
    (hs : Step c i charge m n j) : Ray.DerivativeStep i charge m n j := by
  cases hs with
  | regular => exact .regular
  | primitive _ m _ => exact .primitive m
  | shortExit _ m _ j hr hs hj => exact .shortExit m j hr hs hj
  | alternatingExit m n r w hm hpar =>
    apply Ray.DerivativeStep.signedExit _ _ hm
    simp [alternating_eq, Ray.exitJump, hpar]
  | assignedExit p i m w hi hm parity grant =>
    exact SignedInduction.terminalDerivativeStep c.assigned c.charts p i m w hi hm parity grant

def Ordered (c : Comparisons) (i : Nat) (left : Bool) : List Ray.Site → Prop
  | [] => left = true
  | s :: tail => Step c i s.charge (s.order i) (s.order (i+1)) (Ray.jump left (s.rightPositive i))
      ∧ Ordered c i (s.rightPositive i) tail

theorem Ordered.valid {c : Comparisons} {i : Nat} {left : Bool} {sites : List Ray.Site}
    (h : Ordered c i left sites) : Ray.ValidRow i left sites := by
  induction sites generalizing left with
  | nil => exact h
  | cons s sites ih => exact ⟨h.1.toDerivative, ih h.2⟩

structure Separation (d : Nat) (r : Index.Ray) where
  comparisons : Comparisons
  Node : Type
  root : Node
  sites : Node → List Ray.Site
  height : Node → Nat
  rows : ∀ p i, i < d → Ordered comparisons i false (sites p)
  capacity : ∀ p s, s ∈ sites p → s.realSheets ≤ s.order d
  child : ∀ p s, s ∈ sites p → d < s.order d →
    ∃ q, height q < height p ∧ s.charge = Ray.totalWeight 0 (sites q) ∧
      (s.realSheets : Int) = Ray.realCount (sites q)
  crossings : r.discrepancy = Ray.totalWeight 0 (sites root)
  sheets : (r.realInput : Int) = Ray.realCount (sites root)

def Separation.toRay {d r} (s : Separation d r) : RayCharts d r :=
  ⟨s.Node, s.sites, s.height, s.root, fun p i hi => (s.rows p i hi).valid,
    s.capacity, s.child, s.crossings, s.sheets⟩

/-- This conditional bound uses the finite signed induction and both
oriented real-ray recursions; its analytic input consists of chart data. -/
theorem separated_ray_bound {d r} (s : Separation d r) : r.signedBound d :=
  s.toRay.signedBound

def TangentCharts (d : Nat) (t : Index.Tangent) : Prop :=
  if t.multiplicity ≤ d then
    t.positive.realInput ≤ t.multiplicity ∧ t.negative.realInput ≤ t.multiplicity
  else
    (t.positive.hasOutputMass t.multiplicity d ∧ Nonempty (Separation d t.positive)) ∧
    (t.negative.hasOutputMass t.multiplicity d ∧ Nonempty (Separation d t.negative))

theorem tangentData_of_charts {d t} (h : TangentCharts d t) : TangentData d t := by
  unfold TangentCharts at h
  unfold TangentData
  split <;> rename_i hc
  · simpa [hc] using h
  · simp only [hc, if_false] at h
    obtain ⟨⟨hm, ⟨hp⟩⟩, hn, ⟨hq⟩⟩ := h
    exact ⟨⟨hm, ⟨hp.toRay⟩⟩, hn, ⟨hq.toRay⟩⟩

structure HighCharts (d : Nat) (k : Int) where
  W : Int
  extra : Nat
  angular : HomogeneousBoundary.MonicAngularData d W
  positive : 0 < d
  rays : ∀ t ∈ angular.lines.map HomogeneousBoundary.TangentWithChains.tangent, TangentCharts d t
  winding : k = W + Index.tangentSum Index.Tangent.upperMass
    (angular.lines.map HomogeneousBoundary.TangentWithChains.tangent) + (extra : Int)

def HighCharts.toData {d k} (c : HighCharts d k) : HighDegreeData d k :=
  c.angular.toHighDegree c.positive (fun t ht => tangentData_of_charts (c.rays t ht)) c.winding

theorem HighCharts.refined {d b : Nat} {k : Int} (c : HighCharts d k)
    (h : Index.tangentSum Index.Tangent.realMass
      (c.angular.lines.map HomogeneousBoundary.TangentWithChains.tangent) = 2 * (b : Int)) :
    (b : Int) - (d : Int) ≤ k := c.toData.refined h

end MixedLoewner.ChartAssembly

namespace MixedLoewner.Analytic

/-- The degree of the first nonzero homogeneous term of the actual output,
read from its real Taylor derivatives. -/
def FirstOutputDegree (f : ℂ → ℂ) (e : ℕ) : Prop :=
  (∀ j < e, iteratedFDeriv ℝ j f 0 = 0) ∧ iteratedFDeriv ℝ e f 0 ≠ 0

/-- Open geometric construction at the unique analytic winding. The degree
e=M-d of the effective leading output chooses the appropriate case. -/
def GeometricRealization : Prop :=
  ∀ (u : ℂ → ℝ) (bs : List ℂ), AnalyticAt ℝ u 0 → bs ≠ [] →
    (∀ β ∈ bs, ‖β‖ < 1) → IsolatedZero (mixed bs (asComplex u)) →
    ∀ k : ℤ, HasLocalIndex (mixed bs (asComplex u)) k →
      ∃ e : ℕ, FirstOutputDegree (mixed bs (asComplex u)) e ∧
        if bs.length ≤ e+1 then Nonempty (ChartAssembly.HighCharts bs.length k)
        else ∃ c : LowDegreeData bs.length k, c.turns.length = e

theorem realization_of_geometric (geom : GeometricRealization) : GermRealization := by
  intro u bs hu hbs hadm hi
  obtain ⟨k, hk, _⟩ := exists_unique_mixed_localIndex hu bs hi
  obtain ⟨e, _, data⟩ := geom u bs hu hbs hadm hi k hk
  refine ⟨k, hk, ?_⟩
  split at data
  · obtain ⟨c⟩ := data
    exact Or.inl ⟨c.toData⟩
  · obtain ⟨c, _⟩ := data
    exact Or.inr ⟨c⟩

/-- Checked conditional implication using the signed crossing induction,
ordered real rays, monic angular data, and the local winding. -/
theorem mixed_of_geometric (geom : GeometricRealization) : MixedIndexBound :=
  mixed_of_realization (realization_of_geometric geom)

end MixedLoewner.Analytic
