import MixedLoewner.Assembly
import MixedLoewner.HomogeneousBoundary
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Why monicity forces the homogeneous boundary credit

This module proves the order of a monic differential operator applied to a
Taylor sequence with a sufficiently high zero.  It then builds the mandatory
part of the angular comparison list, with two orientations for each tangent,
and constructs `HighDegreeData` without assuming the numerical boundary bound.
The winding identities and the actual identification of these monic Taylor
operators with the angular Euclidean chain remain analytical inputs.
-/

open scoped BigOperators

namespace MixedLoewner.HomogeneousBoundary

noncomputable def derivCoeff (k : ℕ) (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  (((j+1).ascFactorial k : ℕ) : ℝ) * f (j+k)

private theorem hasOrder_deriv {f : ℕ → ℝ} {m k : ℕ} (hf : HasOrder f m) (hk : k ≤ m) :
    HasOrder (derivCoeff k f) (m-k) := by
  constructor
  · intro j hj
    unfold derivCoeff
    rw [hf.1 _ (by omega), mul_zero]
  · unfold derivCoeff
    have hpos : 0 < ((((m-k)+1).ascFactorial k : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.ascFactorial_pos _ _)
    rw [Nat.sub_add_cancel hk]
    exact mul_ne_zero hpos.ne' hf.2

/-- Coefficient sequence of the operator with top term `∂^k` and lower
Taylor coefficient functions `a_i` multiplying the derivatives of orders
`i < k`. -/
noncomputable def monicAction (k : ℕ) (a : Fin k → ℕ → ℝ) (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  derivCoeff k f j + ∑ i : Fin k, convolution (a i) (derivCoeff i f) j

theorem monic_action_order (k : ℕ) (a : Fin k → ℕ → ℝ) {f : ℕ → ℝ} {m : ℕ}
    (hf : HasOrder f m) (hk : k ≤ m) : HasOrder (monicAction k a f) (m-k) := by
  have lower (j : ℕ) (hle : j ≤ m-k) :
      (∑ i : Fin k, convolution (a i) (derivCoeff i f) j) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hi := i.isLt
    unfold convolution
    apply Finset.sum_eq_zero
    intro t ht
    have htr := Finset.mem_range.mp ht
    have hD := hasOrder_deriv (k := (i : ℕ)) hf (by omega)
    rw [hD.1 t (by omega), mul_zero]
  have hd := hasOrder_deriv hf hk
  constructor
  · intro j hj
    rw [monicAction, lower j hj.le, add_zero]
    exact hd.1 _ hj
  · rw [monicAction, lower _ (le_refl _), add_zero]
    exact hd.2

private theorem hasOrder_unique {f : ℕ → ℝ} {n m : ℕ} (hn : HasOrder f n) (hm : HasOrder f m) :
    n = m := by
  by_contra h
  rcases lt_or_gt_of_ne h with hh | hh
  · exact hn.2 (hm.1 n hh)
  · exact hm.2 (hn.1 m hh)

/-- The two consecutive angular remainder operators applied to the same
input Taylor sequence.  The derivatives have orders `k+1` and `k`. -/
structure MonicSite (m k : ℕ) where
  site : Site
  input : ℕ → ℝ
  input_order : HasOrder input m
  lowerG : Fin (k+1) → ℕ → ℝ
  lowerH : Fin k → ℕ → ℝ
  G_eq : site.G = monicAction (k+1) lowerG input
  H_eq : site.H = monicAction k lowerH input

theorem MonicSite.forced {m k : ℕ} (j : MonicSite m k) (hk : k+1 < m) :
    j.site.r < j.site.h := by
  have hg : HasOrder j.site.G (m-(k+1)) := j.G_eq ▸ monic_action_order _ _ j.input_order hk.le
  have hh : HasOrder j.site.H (m-k) :=
    j.H_eq ▸ monic_action_order _ _ j.input_order (by omega)
  have ordG := hasOrder_unique j.site.G_order hg
  have ordH := hasOrder_unique j.site.H_order hh
  omega

def stepCount (d m : ℕ) := min (d-1) (m-1)

private theorem forced_append (l r : List Site) :
    forcedCount (l ++ r) = forcedCount l + forcedCount r := by
  induction l with
  | nil => simp [forcedCount]
  | cons s l ih => simp [forcedCount, ih, add_assoc]

private theorem forced_nonneg (ss : List Site) : 0 ≤ forcedCount ss := by
  induction ss with
  | nil => simp [forcedCount]
  | cons s ss ih => by_cases h : s.r < s.h <;> simp [forcedCount, h] <;> omega

private theorem forced_eq_length (ss : List Site) (h : ∀ s ∈ ss, s.r < s.h) :
    forcedCount ss = (ss.length : ℤ) := by
  induction ss with
  | nil => simp [forcedCount]
  | cons s ss ih =>
    have head := h s (by simp)
    have tail := ih (fun t ht => h t (by simp [ht]))
    simp [forcedCount, head, tail, add_comm]

def raySites {d m : ℕ} (sites : (k : Fin (stepCount d m)) → MonicSite m k) : List Site :=
  (List.finRange (stepCount d m)).map fun k => (sites k).site

theorem forced_ray_count {d m : ℕ} (sites : (k : Fin (stepCount d m)) → MonicSite m k) :
    forcedCount (raySites sites) = (stepCount d m : ℤ) := by
  rw [forced_eq_length]
  · simp [raySites]
  · intro s hs
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs
    have hk := k.isLt
    have hmin : stepCount d m ≤ m-1 := Nat.min_le_right _ _
    exact (sites k).forced (by omega)

/-- One entry per input tangent, with an actual angular comparison site at
each forced step on each orientation. -/
structure TangentWithChains (d : ℕ) where
  tangent : Index.Tangent
  multiplicity_pos : 0 < tangent.multiplicity
  positiveSites : (k : Fin (stepCount d tangent.multiplicity)) → MonicSite tangent.multiplicity k
  negativeSites : (k : Fin (stepCount d tangent.multiplicity)) → MonicSite tangent.multiplicity k

def namedSites {d : ℕ} : List (TangentWithChains d) → List Site
  | [] => []
  | l :: tail => raySites l.positiveSites ++ raySites l.negativeSites ++ namedSites tail

theorem all_forced_counts {d : ℕ} (ls : List (TangentWithChains d)) :
    forcedCount (namedSites ls) =
      2 * Index.tangentSum (requiredSteps d) (ls.map TangentWithChains.tangent) := by
  induction ls with
  | nil => simp [namedSites, forcedCount, Index.tangentSum]
  | cons t ls ih =>
    simp only [namedSites, forced_append, forced_ray_count, ih, List.map_cons,
      Index.tangentSum, requiredSteps, stepCount]
    omega

/-- The two real angular identities are kept distinct: this structure supplies
the homogeneous winding, while `HighDegreeData` separately needs the
argument principle for the full analytic output. -/
structure MonicAngularData (d : ℕ) (W : ℤ) where
  lines : List (TangentWithChains d)
  otherSites : List Site
  doubledWinding : 2 * (W + (d : ℤ)) =
    2 * Index.tangentSum baseCredit (lines.map TangentWithChains.tangent) +
      gainSum (namedSites lines ++ otherSites)

def MonicAngularData.toAngularData {d : ℕ} {W : ℤ} (a : MonicAngularData d W) :
    AngularData (a.lines.map TangentWithChains.tangent) d W where
  sites := namedSites a.lines ++ a.otherSites
  multiplicities_pos := by
    intro t ht
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp ht
    exact l.multiplicity_pos
  index_identity := a.doubledWinding
  mandatory_steps := by
    rw [forced_append, all_forced_counts]
    have h := forced_nonneg a.otherSites
    omega

/-- Build the high-degree index certificate from angular and ray charts.
This constructor has no boundary inequality or site count premise. -/
def MonicAngularData.toHighDegree {d extra : ℕ} {W k : ℤ} (a : MonicAngularData d W)
    (orderPos : 0 < d)
    (charts : ∀ t ∈ a.lines.map TangentWithChains.tangent, TangentData d t)
    (argumentPrinciple : k = W +
      Index.tangentSum Index.Tangent.upperMass (a.lines.map TangentWithChains.tangent) +
      (extra : ℤ)) : HighDegreeData d k where
  tangents := a.lines.map TangentWithChains.tangent
  displaced := W
  extraUpper := extra
  charts := charts
  boundary := a.toAngularData.boundary_bound orderPos
  argumentPrinciple := argumentPrinciple

end MixedLoewner.HomogeneousBoundary
