import MixedLoewner.Ray
import MixedLoewner.Index

/-! Combine the actual well-founded finite ray theorem with the angular
bookkeeping. A certificate is *data to construct* from a germ. In particular
the terminal comparisons in `Ray.ValidRow` and the angular identities are
genuine hypotheses. No existence theorem for these certificates is assumed. -/

namespace MixedLoewner

/-- A finite-height system of real input separation charts with a designated root. -/
structure RayCharts (d : Nat) (r : Index.Ray) where
  Packet : Type
  sites : Packet → List Ray.Site
  height : Packet → Nat
  root : Packet
  rows : ∀ p i, i < d → Ray.ValidRow i false (sites p)
  capacity : ∀ p s, s ∈ sites p → s.realSheets ≤ s.order d
  separates : ∀ p s, s ∈ sites p → d < s.order d →
    ∃ q, height q < height p ∧ s.charge = Ray.totalWeight 0 (sites q) ∧
      (s.realSheets : Int) = Ray.realCount (sites q)
  crossingCount : r.discrepancy = Ray.totalWeight 0 (sites root)
  realSheetCount : (r.realInput : Int) = Ray.realCount (sites root)

theorem RayCharts.signedBound {d : Nat} {r : Index.Ray} (c : RayCharts d r) :
    r.signedBound d := by
  unfold Index.Ray.signedBound
  rw [c.crossingCount, c.realSheetCount]
  exact Ray.ray_bound d c.sites c.height c.rows c.capacity c.separates c.root

/-- For each high tangent require its two actual chart systems, rather than
assuming the two signed ray bounds. For low tangents only capacities are used. -/
def TangentData (d : Nat) (t : Index.Tangent) : Prop :=
  if t.multiplicity ≤ d then
    t.positive.realInput ≤ t.multiplicity ∧ t.negative.realInput ≤ t.multiplicity
  else
    (t.positive.hasOutputMass t.multiplicity d ∧ Nonempty (RayCharts d t.positive)) ∧
    (t.negative.hasOutputMass t.multiplicity d ∧ Nonempty (RayCharts d t.negative))

theorem TangentData.localBounds {d : Nat} {t : Index.Tangent} (h : TangentData d t) :
    t.localBounds d := by
  unfold TangentData at h
  unfold Index.Tangent.localBounds
  by_cases low : t.multiplicity ≤ d
  · simpa [low] using h
  · simp only [low, if_false] at h ⊢
    obtain ⟨⟨hp, ⟨cp⟩⟩, ⟨hn, ⟨cn⟩⟩⟩ := h
    exact ⟨⟨hp, cp.signedBound⟩, ⟨hn, cn.signedBound⟩⟩

structure HighDegreeData (d : Nat) (k : Int) where
  tangents : List Index.Tangent
  displaced : Int
  extraUpper : Nat
  charts : ∀ t ∈ tangents, TangentData d t
  boundary : -(d : Int) + Index.tangentSum (fun t => t.boundaryCredit d) tangents ≤ displaced
  argumentPrinciple : k = displaced + Index.tangentSum Index.Tangent.upperMass tangents +
    (extraUpper : Int)

theorem HighDegreeData.ordinary {d : Nat} {k : Int} (c : HighDegreeData d k) :
    -(d : Int) ≤ k := by
  have h := Index.global_doubled_branch_bound c.tangents d c.extraUpper c.displaced k
    (fun t ht => (c.charts t ht).localBounds) c.boundary c.argumentPrinciple
  have nonneg (ts : List Index.Tangent) : 0 ≤ Index.tangentSum Index.Tangent.realMass ts := by
    induction ts with
    | nil => simp [Index.tangentSum]
    | cons t ts ih =>
      change 0 ≤ (t.positive.realInput : Int) + (t.negative.realInput : Int) + _
      omega
  have := nonneg c.tangents
  omega

theorem HighDegreeData.refined {d b : Nat} {k : Int} (c : HighDegreeData d k)
    (halfBranches : Index.tangentSum Index.Tangent.realMass c.tangents = 2 * (b : Int)) :
    (b : Int) - (d : Int) ≤ k :=
  Index.global_branch_bound c.tangents d c.extraUpper b c.displaced k
    (fun t ht => (c.charts t ht).localBounds) c.boundary c.argumentPrinciple halfBranches

structure LowDegreeData (d : Nat) (k : Int) where
  turns : List Index.LinearTurn
  degreeBound : turns.length ≤ d
  upperCount : Nat
  argumentPrinciple : k = Index.windingSum turns + (upperCount : Int)

theorem LowDegreeData.ordinary {d : Nat} {k : Int} (c : LowDegreeData d k) : -(d : Int) ≤ k := by
  have h := Index.linear_turns_bound c.turns
  have hdeg := c.degreeBound
  have heq := c.argumentPrinciple
  omega

end MixedLoewner
